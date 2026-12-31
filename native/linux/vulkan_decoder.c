#include "../hardware_decoder.h"
#include "picture_slots.h"
#include "vulkan_instance.h"
#include <errno.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

enum { DEVICES = 4, LAYERS = 17, SETS = 4, PIECES = 16, JOBS = 4, PAST = 64 };
enum { AVC, HEVC, VP9 };
#define FUNCTIONS(use) use(CreateVideoSessionKHR) use(DestroyVideoSessionKHR) use(GetVideoSessionMemoryRequirementsKHR) use(BindVideoSessionMemoryKHR) \
    use(CreateVideoSessionParametersKHR) use(DestroyVideoSessionParametersKHR) use(CmdBeginVideoCodingKHR) use(CmdControlVideoCodingKHR) \
    use(CmdDecodeVideoKHR) use(CmdEndVideoCodingKHR)

typedef struct Device {
    VkPhysicalDevice physical; VkDevice device; VkQueue queue; uint32_t family; int reports;
    VkVideoCodecOperationFlagsKHR codecs; VkPhysicalDeviceMemoryProperties memory; struct { FUNCTIONS(BW_VULKAN_FIELD) } vk;
    pthread_mutex_t lock; int lost;
} Device;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static Device devices[DEVICES]; static int open_devices;

typedef struct Profile { VkVideoProfileInfoKHR info; VkVideoDecodeH264ProfileInfoKHR avc; VkVideoDecodeH265ProfileInfoKHR hevc; VkVideoDecodeVP9ProfileInfoKHR vp9; VkVideoProfileListInfoKHR list; } Profile;
typedef struct Limits { VkVideoCapabilitiesKHR any; VkVideoDecodeCapabilitiesKHR decode; VkVideoDecodeH264CapabilitiesKHR avc; VkVideoDecodeH265CapabilitiesKHR hevc; VkVideoDecodeVP9CapabilitiesKHR vp9; } Limits;
typedef struct Sets { VkVideoSessionParametersKHR handle; union { BWAvcSets avc; BWHevcSets hevc; } from; } Sets;

typedef struct Job {
    int64_t number; int running, asked; VkBuffer buffer; VkDeviceMemory memory; uint8_t *bytes; size_t capacity; uint32_t *slices; size_t slice_capacity;
    VkQueryPool query; VkCommandPool pool; VkCommandBuffer commands; VkFence fence;
} Job;
struct BWHardwareDecoder {
    Device *on; int codec, deep, layers, prefix, ready, failed; VkExtent2D coded, least; Profile profile; VkDeviceSize alignment;
    VkVideoSessionKHR session; VkDeviceMemory pieces[PIECES]; int piece_count;
    Sets sets[SETS]; int next_set;
    VkImage image; VkDeviceMemory image_memory; VkImageView view; int layer_of[16];
    VkExtent2D sizes[LAYERS];
    Job jobs[JOBS]; int64_t number, start;
    int64_t starts[PAST]; uint8_t bad[PAST];
    BWSlots slots;
};

static VkVideoCodecOperationFlagBitsKHR operation(int codec) {
    return codec == AVC ? VK_VIDEO_CODEC_OPERATION_DECODE_H264_BIT_KHR : codec == HEVC ? VK_VIDEO_CODEC_OPERATION_DECODE_H265_BIT_KHR : VK_VIDEO_CODEC_OPERATION_DECODE_VP9_BIT_KHR;
}
static VkFormat format_of(int deep) { return deep ? VK_FORMAT_G10X6_B10X6R10X6_2PLANE_420_UNORM_3PACK16 : VK_FORMAT_G8_B8R8_2PLANE_420_UNORM; }
static void fill_profile(Profile *p, int codec, int deep) {
    VkVideoComponentBitDepthFlagsKHR depth = deep ? VK_VIDEO_COMPONENT_BIT_DEPTH_10_BIT_KHR : VK_VIDEO_COMPONENT_BIT_DEPTH_8_BIT_KHR;
    p->avc = (VkVideoDecodeH264ProfileInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_PROFILE_INFO_KHR, .stdProfileIdc = STD_VIDEO_H264_PROFILE_IDC_HIGH,
        .pictureLayout = VK_VIDEO_DECODE_H264_PICTURE_LAYOUT_PROGRESSIVE_KHR};
    p->hevc = (VkVideoDecodeH265ProfileInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_PROFILE_INFO_KHR,
        .stdProfileIdc = deep ? STD_VIDEO_H265_PROFILE_IDC_MAIN_10 : STD_VIDEO_H265_PROFILE_IDC_MAIN};
    p->vp9 = (VkVideoDecodeVP9ProfileInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_VP9_PROFILE_INFO_KHR, .stdProfile = deep ? STD_VIDEO_VP9_PROFILE_2 : STD_VIDEO_VP9_PROFILE_0};
    p->info = (VkVideoProfileInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_PROFILE_INFO_KHR, .pNext = codec == AVC ? (void *)&p->avc : codec == HEVC ? (void *)&p->hevc : (void *)&p->vp9,
        .videoCodecOperation = operation(codec), .chromaSubsampling = VK_VIDEO_CHROMA_SUBSAMPLING_420_BIT_KHR, .lumaBitDepth = depth, .chromaBitDepth = depth};
    p->list = (VkVideoProfileListInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_PROFILE_LIST_INFO_KHR, .profileCount = 1, .pProfiles = &p->info};
}

static int has(const VkExtensionProperties *all, uint32_t count, const char *name) {
    for (uint32_t i = 0; i < count; ++i) if (!strcmp(all[i].extensionName, name)) return 1;
    return 0;
}

static int open_device(VkPhysicalDevice physical, VkVideoCodecOperationFlagBitsKHR codec) {
    VkPhysicalDeviceProperties about; vkGetPhysicalDeviceProperties(physical, &about);
    if (about.apiVersion < VK_API_VERSION_1_3) return 0;
    VkQueueFamilyVideoPropertiesKHR video[32]; VkQueueFamilyQueryResultStatusPropertiesKHR reports[32]; VkQueueFamilyProperties2 families[32]; uint32_t kinds = 32, family = 32;
    for (int i = 0; i < 32; ++i) {
        reports[i] = (VkQueueFamilyQueryResultStatusPropertiesKHR){.sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_QUERY_RESULT_STATUS_PROPERTIES_KHR};
        video[i] = (VkQueueFamilyVideoPropertiesKHR){.sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR, .pNext = &reports[i]};
        families[i] = (VkQueueFamilyProperties2){.sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2, .pNext = &video[i]};
    }
    vkGetPhysicalDeviceQueueFamilyProperties2(physical, &kinds, families);
    for (uint32_t i = 0; i < kinds && family == 32; ++i) {
        const VkQueueFlags both = VK_QUEUE_VIDEO_DECODE_BIT_KHR | VK_QUEUE_TRANSFER_BIT;
        if ((families[i].queueFamilyProperties.queueFlags & both) == both && (video[i].videoCodecOperations & codec)) family = i;
    }
    if (family == 32) return 0;
    uint32_t count = 0; VkExtensionProperties *all = NULL; const char *names[6]; uint32_t used = 0;
    if (vkEnumerateDeviceExtensionProperties(physical, NULL, &count, NULL) < 0 || !(all = calloc(count + 1, sizeof *all))) return 0;
    if (vkEnumerateDeviceExtensionProperties(physical, NULL, &count, all) < 0) count = 0;
    const char *const wanted[] = {VK_KHR_VIDEO_QUEUE_EXTENSION_NAME, VK_KHR_VIDEO_DECODE_QUEUE_EXTENSION_NAME, VK_EXT_EXTERNAL_MEMORY_HOST_EXTENSION_NAME,
        VK_KHR_VIDEO_DECODE_H264_EXTENSION_NAME, VK_KHR_VIDEO_DECODE_H265_EXTENSION_NAME, VK_KHR_VIDEO_DECODE_VP9_EXTENSION_NAME};
    int complete = 1, vp9 = has(all, count, VK_KHR_VIDEO_DECODE_VP9_EXTENSION_NAME);
    for (int i = 0; i < 6; ++i) if (has(all, count, wanted[i])) names[used++] = wanted[i]; else if (i < 3) complete = 0;
    free(all);
    if (!complete) return 0;
    Device *d = &devices[open_devices];
    *d = (Device){.physical = physical, .family = family, .codecs = video[family].videoCodecOperations, .reports = reports[family].queryResultStatusSupport == VK_TRUE};
    float priority = 1;
    VkDeviceQueueCreateInfo queue = {.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = family, .queueCount = 1, .pQueuePriorities = &priority};
    VkPhysicalDeviceVideoDecodeVP9FeaturesKHR tiles = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VIDEO_DECODE_VP9_FEATURES_KHR, .videoDecodeVP9 = VK_TRUE};
    VkPhysicalDeviceVulkan13Features features = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .pNext = vp9 ? &tiles : NULL, .synchronization2 = VK_TRUE};
    VkDeviceCreateInfo info = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &features, .queueCreateInfoCount = 1, .pQueueCreateInfos = &queue,
        .enabledExtensionCount = used, .ppEnabledExtensionNames = names};
    if (vkCreateDevice(physical, &info, NULL, &d->device) < 0) return 0;
#define FIND(name) d->vk.name = (PFN_vk##name)vkGetDeviceProcAddr(d->device, "vk" #name); if (!d->vk.name) { vkDestroyDevice(d->device, NULL); return 0; }
    FUNCTIONS(FIND)
    vkGetDeviceQueue(d->device, family, 0, &d->queue); vkGetPhysicalDeviceMemoryProperties(physical, &d->memory);
    pthread_mutex_init(&d->lock, NULL); ++open_devices;
    return 1;
}
static Device *find_device(VkVideoCodecOperationFlagBitsKHR codec) {
    Device *found = NULL;
    pthread_mutex_lock(&lock);
    for (int i = 0; i < open_devices && !found; ++i) if (!devices[i].lost && (devices[i].codecs & codec)) found = &devices[i];
    const VkInstance instance = found ? VK_NULL_HANDLE : bw_vulkan()->instance;
    VkPhysicalDevice physical[16]; uint32_t count = 16;
    if (!instance || vkEnumeratePhysicalDevices(instance, &count, physical) < 0) count = 0;
    for (uint32_t i = 0; i < count && !found && open_devices < DEVICES; ++i) {
        int known = 0;
        for (int j = 0; j < open_devices; ++j) known |= devices[j].physical == physical[i];
        if (!known && open_device(physical[i], codec)) found = &devices[open_devices - 1];
    }
    pthread_mutex_unlock(&lock);
    return found;
}

static VkDeviceMemory allocate(const Device *on, const VkMemoryRequirements *need, VkMemoryPropertyFlags must, VkMemoryPropertyFlags better) {
    for (int round = better ? 0 : 1; round < 2; ++round) for (uint32_t i = 0; i < on->memory.memoryTypeCount; ++i) {
        VkMemoryPropertyFlags wanted = round ? must : must | better; VkDeviceMemory memory;
        if (!(need->memoryTypeBits & 1u << i) || (on->memory.memoryTypes[i].propertyFlags & wanted) != wanted) continue;
        VkMemoryAllocateInfo info = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .allocationSize = need->size, .memoryTypeIndex = i};
        if (vkAllocateMemory(on->device, &info, NULL, &memory) >= 0) return memory;
    }
    return VK_NULL_HANDLE;
}
static void drop_buffer(const BWHardwareDecoder *d, Job *j) {
    vkDestroyBuffer(d->on->device, j->buffer, NULL); vkFreeMemory(d->on->device, j->memory, NULL);
    j->buffer = VK_NULL_HANDLE; j->memory = VK_NULL_HANDLE; j->bytes = NULL; j->capacity = 0;
}
static void lose(BWHardwareDecoder *d) { pthread_mutex_lock(&lock); d->on->lost = d->failed = 1; pthread_mutex_unlock(&lock); }

static void wait_until(BWHardwareDecoder *d, int64_t number) {
    for (int i = 0; i < JOBS; ++i) {
        Job *j = &d->jobs[i]; int32_t status = VK_QUERY_RESULT_STATUS_COMPLETE_KHR;
        if (!j->running || j->number > number) continue;
        // A device that takes this long has failed, and will not write any more.
        if (vkWaitForFences(d->on->device, 1, &j->fence, VK_TRUE, 10000000000u) != VK_SUCCESS) { lose(d); status = VK_QUERY_RESULT_STATUS_ERROR_KHR; }
        else if (j->asked && vkGetQueryPoolResults(d->on->device, j->query, 0, 1, sizeof status, &status, sizeof status, VK_QUERY_RESULT_WITH_STATUS_BIT_KHR) != VK_SUCCESS) status = VK_QUERY_RESULT_STATUS_ERROR_KHR;
        // NVIDIA's driver has another positive status for a picture whose damage it hides.
        j->running = 0; d->bad[j->number % PAST] = status != VK_QUERY_RESULT_STATUS_COMPLETE_KHR;
    }
}
void bw_hardware_decoder_close(BWHardwareDecoder *d) {
    if (!d) return;
    if (d->on) {
        VkDevice device = d->on->device;
        wait_until(d, INT64_MAX); bw_slots_close(&d->slots);
        for (int i = 0; i < JOBS; ++i) {
            Job *j = &d->jobs[i]; drop_buffer(d, j); free(j->slices);
            vkDestroyQueryPool(device, j->query, NULL); vkDestroyFence(device, j->fence, NULL); vkDestroyCommandPool(device, j->pool, NULL);
        }
        for (int i = 0; i < SETS; ++i) if (d->sets[i].handle) d->on->vk.DestroyVideoSessionParametersKHR(device, d->sets[i].handle, NULL);
        if (d->session) d->on->vk.DestroyVideoSessionKHR(device, d->session, NULL);
        for (int i = 0; i < d->piece_count; ++i) vkFreeMemory(device, d->pieces[i], NULL);
        vkDestroyImageView(device, d->view, NULL); vkDestroyImage(device, d->image, NULL); vkFreeMemory(device, d->image_memory, NULL);
    }
    free(d);
}
int32_t bw_hardware_decoder_needs_headers(void) { return 1; }
int32_t bw_hardware_decoder_lead(void) { return JOBS - 1; }

static uint32_t active(const BWHardwareDecoder *d) { return d->codec == VP9 ? 3 : (uint32_t)d->layers - 1; }
static int able(BWHardwareDecoder *d, Limits *limits) {
    PFN_vkGetPhysicalDeviceVideoCapabilitiesKHR ask = (PFN_vkGetPhysicalDeviceVideoCapabilitiesKHR)vkGetInstanceProcAddr(bw_vulkan()->instance, "vkGetPhysicalDeviceVideoCapabilitiesKHR");
    PFN_vkGetPhysicalDeviceVideoFormatPropertiesKHR formats = (PFN_vkGetPhysicalDeviceVideoFormatPropertiesKHR)vkGetInstanceProcAddr(bw_vulkan()->instance, "vkGetPhysicalDeviceVideoFormatPropertiesKHR");
    limits->avc = (VkVideoDecodeH264CapabilitiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_CAPABILITIES_KHR};
    limits->hevc = (VkVideoDecodeH265CapabilitiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_CAPABILITIES_KHR};
    limits->vp9 = (VkVideoDecodeVP9CapabilitiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_VP9_CAPABILITIES_KHR};
    limits->decode = (VkVideoDecodeCapabilitiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_CAPABILITIES_KHR,
        .pNext = d->codec == AVC ? (void *)&limits->avc : d->codec == HEVC ? (void *)&limits->hevc : (void *)&limits->vp9};
    limits->any = (VkVideoCapabilitiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_CAPABILITIES_KHR, .pNext = &limits->decode};
    if (!ask || !formats || ask(d->on->physical, &d->profile.info, &limits->any) < 0) return 0;
    if (!(limits->decode.flags & VK_VIDEO_DECODE_CAPABILITY_DPB_AND_OUTPUT_COINCIDE_BIT_KHR) || d->layers > (int)limits->any.maxDpbSlots ||
        active(d) > limits->any.maxActiveReferencePictures || d->coded.width < limits->any.minCodedExtent.width || d->coded.height < limits->any.minCodedExtent.height ||
        d->coded.width > limits->any.maxCodedExtent.width || d->coded.height > limits->any.maxCodedExtent.height) return 0;
    VkPhysicalDeviceVideoFormatInfoKHR info = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VIDEO_FORMAT_INFO_KHR, .pNext = &d->profile.list,
        .imageUsage = VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR | VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR | VK_IMAGE_USAGE_TRANSFER_SRC_BIT};
    VkVideoFormatPropertiesKHR offered[16]; uint32_t count = 16;
    for (int i = 0; i < 16; ++i) offered[i] = (VkVideoFormatPropertiesKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_FORMAT_PROPERTIES_KHR};
    if (formats(d->on->physical, &info, &count, offered) < 0) return 0;
    for (uint32_t i = 0; i < count; ++i) if (offered[i].format == format_of(d->deep) && offered[i].imageTiling == VK_IMAGE_TILING_OPTIMAL) return 1;
    return 0;
}
static int make_session(BWHardwareDecoder *d, const Limits *limits) {
    VkVideoSessionCreateInfoKHR info = {.sType = VK_STRUCTURE_TYPE_VIDEO_SESSION_CREATE_INFO_KHR, .queueFamilyIndex = d->on->family, .pVideoProfile = &d->profile.info,
        .pictureFormat = format_of(d->deep), .referencePictureFormat = format_of(d->deep), .maxCodedExtent = d->coded, .maxDpbSlots = (uint32_t)d->layers,
        .maxActiveReferencePictures = active(d), .pStdHeaderVersion = &limits->any.stdHeaderVersion};
    if (d->on->vk.CreateVideoSessionKHR(d->on->device, &info, NULL, &d->session) < 0) return 0;
    VkVideoSessionMemoryRequirementsKHR need[PIECES]; VkBindVideoSessionMemoryInfoKHR bind[PIECES]; uint32_t count = PIECES;
    for (int i = 0; i < PIECES; ++i) need[i] = (VkVideoSessionMemoryRequirementsKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_SESSION_MEMORY_REQUIREMENTS_KHR};
    if (d->on->vk.GetVideoSessionMemoryRequirementsKHR(d->on->device, d->session, &count, need) != VK_SUCCESS) return 0;
    for (uint32_t i = 0; i < count; ++i) {
        VkDeviceMemory piece = allocate(d->on, &need[i].memoryRequirements, 0, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
        if (!piece) return 0;
        d->pieces[d->piece_count++] = piece;
        bind[i] = (VkBindVideoSessionMemoryInfoKHR){.sType = VK_STRUCTURE_TYPE_BIND_VIDEO_SESSION_MEMORY_INFO_KHR, .memoryBindIndex = need[i].memoryBindIndex,
            .memory = piece, .memorySize = need[i].memoryRequirements.size};
    }
    return d->on->vk.BindVideoSessionMemoryKHR(d->on->device, d->session, count, bind) >= 0;
}

static int make_image(BWHardwareDecoder *d, const Limits *limits) {
    uint32_t across = limits->any.pictureAccessGranularity.width, down = limits->any.pictureAccessGranularity.height; VkDevice device = d->on->device;
    VkImageCreateInfo info = {.sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .pNext = &d->profile.list, .imageType = VK_IMAGE_TYPE_2D, .format = format_of(d->deep),
        .extent = {(d->coded.width + across - 1) / across * across, (d->coded.height + down - 1) / down * down, 1}, .mipLevels = 1, .arrayLayers = (uint32_t)d->layers,
        .samples = VK_SAMPLE_COUNT_1_BIT, .tiling = VK_IMAGE_TILING_OPTIMAL,
        .usage = VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR | VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR | VK_IMAGE_USAGE_TRANSFER_SRC_BIT};
    if (vkCreateImage(device, &info, NULL, &d->image) < 0) return 0;
    VkMemoryRequirements need; vkGetImageMemoryRequirements(device, d->image, &need);
    d->image_memory = allocate(d->on, &need, 0, VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT);
    if (!d->image_memory || vkBindImageMemory(device, d->image, d->image_memory, 0) < 0) return 0;
    VkImageViewUsageCreateInfo usage = {.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_USAGE_CREATE_INFO, .usage = VK_IMAGE_USAGE_VIDEO_DECODE_DST_BIT_KHR | VK_IMAGE_USAGE_VIDEO_DECODE_DPB_BIT_KHR};
    VkImageViewCreateInfo view = {.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .pNext = &usage, .image = d->image, .viewType = VK_IMAGE_VIEW_TYPE_2D_ARRAY,
        .format = info.format, .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, info.arrayLayers}};
    return vkCreateImageView(device, &view, NULL, &d->view) >= 0;
}
static int make_job(const BWHardwareDecoder *d, Job *j) {
    VkDevice device = d->on->device;
    VkCommandPoolCreateInfo pool = {.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = d->on->family};
    VkFenceCreateInfo fence = {.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
    VkQueryPoolCreateInfo query = {.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .pNext = &d->profile.info, .queryType = VK_QUERY_TYPE_RESULT_STATUS_ONLY_KHR, .queryCount = 1};
    if (vkCreateCommandPool(device, &pool, NULL, &j->pool) < 0 || vkCreateFence(device, &fence, NULL, &j->fence) < 0 ||
        (d->on->reports && vkCreateQueryPool(device, &query, NULL, &j->query) < 0)) return 0;
    VkCommandBufferAllocateInfo commands = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = j->pool, .commandBufferCount = 1};
    return vkAllocateCommandBuffers(device, &commands, &j->commands) >= 0;
}
static int make_jobs(BWHardwareDecoder *d) {
    for (int i = 0; i < JOBS; ++i) if (!make_job(d, &d->jobs[i])) return 0;
    return 1;
}
BWHardwareDecoder *bw_hardware_decoder_open(int32_t codec, const uint8_t *config, int64_t size, int32_t width, int32_t height,
                                            int32_t deep, int32_t full, int32_t references) {
    (void)full;
    static const uint8_t length[] = {4, 21};
    if (codec < AVC || codec > VP9 || (codec != VP9 && size <= length[codec])) return NULL;
    BWHardwareDecoder *d = calloc(1, sizeof *d); Limits limits;
    if (!d) return NULL;
    d->codec = codec; d->deep = deep; d->layers = references < 1 ? 2 : references + 1; d->prefix = codec == VP9 ? 0 : (config[length[codec]] & 3) + 1;
    d->coded = (VkExtent2D){(uint32_t)width, (uint32_t)height};
    for (int i = 0; i < 16; ++i) d->layer_of[i] = -1;
    fill_profile(&d->profile, codec, deep);
    if (d->layers > LAYERS || width < 1 || height < 1 || !(d->on = find_device(operation(codec))) || !able(d, &limits) || !make_session(d, &limits) ||
        !make_image(d, &limits) || !make_jobs(d) || !bw_slots_open(&d->slots, d->on->device, vkGetDeviceProcAddr, &d->on->memory, (BWDeviceOwner){0})) {
        bw_hardware_decoder_close(d); return NULL;
    }
    d->alignment = limits.any.minBitstreamBufferSizeAlignment ? limits.any.minBitstreamBufferSizeAlignment : 1; d->least = limits.any.minCodedExtent;
    return d;
}

static uint32_t level_of(int32_t level, const uint8_t *known, uint32_t count) {
    uint32_t i = 0;
    while (i + 1 < count && known[i] < level) ++i;
    return i;
}
static VkResult make_avc(const BWHardwareDecoder *d, const BWPicture *about, VkVideoSessionParametersCreateInfoKHR *info, VkVideoSessionParametersKHR *made) {
    static const uint8_t levels[] = {10, 11, 12, 13, 20, 21, 22, 30, 31, 32, 40, 41, 42, 50, 51, 52, 60, 61, 62};
    const BWAvcSets *a = &about->avc; StdVideoH264ScalingLists lists = {.scaling_list_present_mask = 255}; int scaled = 0;
    for (int i = 0; i < 224; ++i) scaled |= a->scaling[i] != 16;
    memcpy(lists.ScalingList4x4, a->scaling, 96); memcpy(lists.ScalingList8x8, a->scaling + 96, 128);
    int32_t right = a->columns * 16 - about->area[0] - about->area[2], bottom = a->rows * 16 - about->area[1] - about->area[3];
    StdVideoH264SequenceParameterSet s = {.flags = {.direct_8x8_inference_flag = a->direct8 != 0, .frame_mbs_only_flag = 1, .delta_pic_order_always_zero_flag = a->order_zero != 0,
            .frame_cropping_flag = (about->area[0] | about->area[1] | right | bottom) != 0},
        .profile_idc = (StdVideoH264ProfileIdc)a->profile, .level_idc = (StdVideoH264LevelIdc)level_of(a->level, levels, sizeof levels), .chroma_format_idc = STD_VIDEO_H264_CHROMA_FORMAT_IDC_420,
        .seq_parameter_set_id = (uint8_t)a->sequence, .log2_max_frame_num_minus4 = (uint8_t)(a->frame_bits - 4), .pic_order_cnt_type = (StdVideoH264PocType)a->order_kind,
        .offset_for_non_ref_pic = a->order_outside, .offset_for_top_to_bottom_field = a->order_bottom, .log2_max_pic_order_cnt_lsb_minus4 = (uint8_t)(a->order_bits > 4 ? a->order_bits - 4 : 0),
        .num_ref_frames_in_pic_order_cnt_cycle = (uint8_t)a->cycles, .max_num_ref_frames = (uint8_t)a->references, .pic_width_in_mbs_minus1 = (uint32_t)a->columns - 1,
        .pic_height_in_map_units_minus1 = (uint32_t)a->rows - 1, .frame_crop_left_offset = (uint32_t)about->area[0] / 2, .frame_crop_right_offset = (uint32_t)right / 2,
        .frame_crop_top_offset = (uint32_t)about->area[1] / 2, .frame_crop_bottom_offset = (uint32_t)bottom / 2, .pOffsetForRefFrame = a->cycle};
    StdVideoH264PictureParameterSet p = {.flags = {.transform_8x8_mode_flag = a->transform8 != 0, .redundant_pic_cnt_present_flag = a->redundant != 0,
            .constrained_intra_pred_flag = a->constrained != 0, .deblocking_filter_control_present_flag = a->deblock != 0, .weighted_pred_flag = a->weighted != 0,
            .bottom_field_pic_order_in_frame_present_flag = a->order_present != 0, .entropy_coding_mode_flag = a->cabac != 0, .pic_scaling_matrix_present_flag = scaled != 0},
        .seq_parameter_set_id = (uint8_t)a->sequence, .pic_parameter_set_id = (uint8_t)a->parameters, .num_ref_idx_l0_default_active_minus1 = (uint8_t)(a->active[0] - 1),
        .num_ref_idx_l1_default_active_minus1 = (uint8_t)(a->active[1] - 1), .weighted_bipred_idc = (StdVideoH264WeightedBipredIdc)a->bipred, .pic_init_qp_minus26 = (int8_t)(a->qp - 26),
        .chroma_qp_index_offset = (int8_t)a->chroma[0], .second_chroma_qp_index_offset = (int8_t)a->chroma[1], .pScalingLists = scaled ? &lists : NULL};
    VkVideoDecodeH264SessionParametersAddInfoKHR add = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_SESSION_PARAMETERS_ADD_INFO_KHR, .stdSPSCount = 1, .pStdSPSs = &s,
        .stdPPSCount = 1, .pStdPPSs = &p};
    VkVideoDecodeH264SessionParametersCreateInfoKHR room = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_SESSION_PARAMETERS_CREATE_INFO_KHR, .maxStdSPSCount = 1, .maxStdPPSCount = 1,
        .pParametersAddInfo = &add};
    info->pNext = &room;
    return d->on->vk.CreateVideoSessionParametersKHR(d->on->device, info, NULL, made);
}
static VkResult make_hevc(const BWHardwareDecoder *d, const BWPicture *about, VkVideoSessionParametersCreateInfoKHR *info, VkVideoSessionParametersKHR *made) {
    static const uint8_t levels[] = {30, 60, 63, 90, 93, 120, 123, 150, 153, 156, 180, 183, 186};
    const BWHevcSets *h = &about->hevc; StdVideoH265DecPicBufMgr stay = {0}; StdVideoH265ShortTermRefPicSet sets[64]; StdVideoH265LongTermRefPicsSps lasting = {.used_by_curr_pic_lt_sps_flag = (uint32_t)h->long_used};
    if (h->set_count > 64 || h->long_count > 32 || h->layers > 7 || h->columns < 1 || h->columns > 20 || h->rows_of_tiles < 1 || h->rows_of_tiles > 22) return VK_ERROR_UNKNOWN;
    StdVideoH265ScalingLists lists; memcpy(&lists, h->lists, sizeof lists); _Static_assert(sizeof lists == sizeof h->lists, "scaling lists");
    for (int i = 0; i < 7; ++i) stay.max_dec_pic_buffering_minus1[i] = stay.max_num_reorder_pics[i] = (uint8_t)h->references;
    for (int i = 0; i < h->long_count; ++i) lasting.lt_ref_pic_poc_lsb_sps[i] = (uint32_t)h->long_order[i];
    memset(sets, 0, sizeof sets);
    for (int i = 0; i < h->set_count; ++i) {
        int before = h->set_before[i], after = h->set_size[i] - before; uint32_t used = (uint32_t)h->set_used[i];
        sets[i].num_negative_pics = (uint8_t)before; sets[i].num_positive_pics = (uint8_t)after;
        sets[i].used_by_curr_pic_s0_flag = (uint16_t)(used & ((1u << before) - 1)); sets[i].used_by_curr_pic_s1_flag = (uint16_t)(used >> before);
        for (int j = 0, last = 0; j < before && j < 16; ++j) { int delta = -h->set_delta[16 * i + j]; sets[i].delta_poc_s0_minus1[j] = (uint16_t)(delta - last - 1); last = delta; }
        for (int j = 0, last = 0; j < after && before + j < 16; ++j) { int delta = h->set_delta[16 * i + before + j]; sets[i].delta_poc_s1_minus1[j] = (uint16_t)(delta - last - 1); last = delta; }
    }
    StdVideoH265ProfileTierLevel level = {.flags = {.general_progressive_source_flag = 1, .general_frame_only_constraint_flag = 1},
        .general_profile_idc = d->deep ? STD_VIDEO_H265_PROFILE_IDC_MAIN_10 : STD_VIDEO_H265_PROFILE_IDC_MAIN, .general_level_idc = (StdVideoH265LevelIdc)level_of(h->level, levels, sizeof levels)};
    int32_t right = h->width - about->area[0] - about->area[2], bottom = h->height - about->area[1] - about->area[3];
    StdVideoH265VideoParameterSet v = {.vps_video_parameter_set_id = (uint8_t)h->video, .vps_max_sub_layers_minus1 = (uint8_t)(h->layers - 1), .pDecPicBufMgr = &stay, .pProfileTierLevel = &level};
    StdVideoH265SequenceParameterSet s = {.flags = {.conformance_window_flag = (about->area[0] | about->area[1] | right | bottom) != 0, .sps_sub_layer_ordering_info_present_flag = 1,
            .amp_enabled_flag = h->amp != 0, .sample_adaptive_offset_enabled_flag = h->sao != 0, .long_term_ref_pics_present_flag = h->long_term != 0,
            .scaling_list_enabled_flag = h->scaled != 0, .sps_scaling_list_data_present_flag = h->scaled != 0,
            .pcm_enabled_flag = h->pcm_max >= h->pcm_min, .pcm_loop_filter_disabled_flag = h->pcm_kept != 0, .sps_temporal_mvp_enabled_flag = h->temporal != 0, .strong_intra_smoothing_enabled_flag = h->smoothing != 0},
        .chroma_format_idc = STD_VIDEO_H265_CHROMA_FORMAT_IDC_420, .pic_width_in_luma_samples = (uint32_t)h->width, .pic_height_in_luma_samples = (uint32_t)h->height,
        .sps_video_parameter_set_id = (uint8_t)h->video, .sps_max_sub_layers_minus1 = (uint8_t)(h->layers - 1), .sps_seq_parameter_set_id = (uint8_t)h->sequence,
        .bit_depth_luma_minus8 = (uint8_t)(h->depth - 8), .bit_depth_chroma_minus8 = (uint8_t)(h->depth - 8), .log2_max_pic_order_cnt_lsb_minus4 = (uint8_t)(h->order_bits - 4),
        .log2_min_luma_coding_block_size_minus3 = (uint8_t)(h->min_block - 3), .log2_diff_max_min_luma_coding_block_size = (uint8_t)(h->block - h->min_block),
        .log2_min_luma_transform_block_size_minus2 = (uint8_t)(h->min_transform - 2), .log2_diff_max_min_luma_transform_block_size = (uint8_t)(h->max_transform - h->min_transform),
        .max_transform_hierarchy_depth_inter = (uint8_t)h->inter_depth, .max_transform_hierarchy_depth_intra = (uint8_t)h->intra_depth, .num_short_term_ref_pic_sets = (uint8_t)h->set_count,
        .num_long_term_ref_pics_sps = (uint8_t)h->long_count, .conf_win_left_offset = (uint32_t)about->area[0] / 2, .conf_win_right_offset = (uint32_t)right / 2,
        .conf_win_top_offset = (uint32_t)about->area[1] / 2, .conf_win_bottom_offset = (uint32_t)bottom / 2, .pProfileTierLevel = &level, .pDecPicBufMgr = &stay,
        .pcm_sample_bit_depth_luma_minus1 = (uint8_t)(h->pcm_luma - 1), .pcm_sample_bit_depth_chroma_minus1 = (uint8_t)(h->pcm_chroma - 1),
        .log2_min_pcm_luma_coding_block_size_minus3 = (uint8_t)(h->pcm_min - 3), .log2_diff_max_min_pcm_luma_coding_block_size = (uint8_t)(h->pcm_max - h->pcm_min),
        .pScalingLists = h->scaled ? &lists : NULL, .pShortTermRefPicSet = sets, .pLongTermRefPicsSps = &lasting};
    StdVideoH265PictureParameterSet p = {.flags = {.dependent_slice_segments_enabled_flag = h->dependent != 0, .sign_data_hiding_enabled_flag = h->hiding != 0, .cabac_init_present_flag = h->cabac_init != 0,
            .constrained_intra_pred_flag = h->constrained != 0, .transform_skip_enabled_flag = h->transform_skip != 0, .cu_qp_delta_enabled_flag = h->qp_depth >= 0,
            .pps_slice_chroma_qp_offsets_present_flag = h->slice_chroma != 0, .weighted_pred_flag = h->weighted != 0, .weighted_bipred_flag = h->weighted_bi != 0,
            .transquant_bypass_enabled_flag = h->bypass != 0, .entropy_coding_sync_enabled_flag = h->rows != 0, .tiles_enabled_flag = h->columns * h->rows_of_tiles > 1,
            .uniform_spacing_flag = h->uniform != 0, .loop_filter_across_tiles_enabled_flag = h->across_tiles != 0,
            .pps_loop_filter_across_slices_enabled_flag = h->across != 0, .deblocking_filter_control_present_flag = (h->override_filter | h->filter_off | h->beta | h->tc) != 0,
            .deblocking_filter_override_enabled_flag = h->override_filter != 0, .pps_deblocking_filter_disabled_flag = h->filter_off != 0, .lists_modification_present_flag = h->list_change != 0,
            .slice_segment_header_extension_present_flag = h->header_extension != 0},
        .pps_pic_parameter_set_id = (uint8_t)h->parameters, .pps_seq_parameter_set_id = (uint8_t)h->sequence, .sps_video_parameter_set_id = (uint8_t)h->video,
        .num_extra_slice_header_bits = (uint8_t)h->extra_bits, .num_ref_idx_l0_default_active_minus1 = (uint8_t)(h->active[0] - 1), .num_ref_idx_l1_default_active_minus1 = (uint8_t)(h->active[1] - 1),
        .init_qp_minus26 = (int8_t)(h->qp - 26), .diff_cu_qp_delta_depth = (uint8_t)(h->qp_depth > 0 ? h->qp_depth : 0), .pps_cb_qp_offset = (int8_t)h->chroma[0], .pps_cr_qp_offset = (int8_t)h->chroma[1],
        .pps_beta_offset_div2 = (int8_t)h->beta, .pps_tc_offset_div2 = (int8_t)h->tc, .log2_parallel_merge_level_minus2 = (uint8_t)(h->merge_level - 2),
        .num_tile_columns_minus1 = (uint8_t)(h->columns - 1), .num_tile_rows_minus1 = (uint8_t)(h->rows_of_tiles - 1)};
    if (h->pcm_max < h->pcm_min) s.pcm_sample_bit_depth_luma_minus1 = s.pcm_sample_bit_depth_chroma_minus1 = s.log2_min_pcm_luma_coding_block_size_minus3 = s.log2_diff_max_min_pcm_luma_coding_block_size = 0;
    for (int i = 0; i < h->columns - 1; ++i) p.column_width_minus1[i] = (uint16_t)(h->widths[i] - 1);
    for (int i = 0; i < h->rows_of_tiles - 1; ++i) p.row_height_minus1[i] = (uint16_t)(h->heights[i] - 1);
    VkVideoDecodeH265SessionParametersAddInfoKHR add = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_SESSION_PARAMETERS_ADD_INFO_KHR, .stdVPSCount = 1, .pStdVPSs = &v,
        .stdSPSCount = 1, .pStdSPSs = &s, .stdPPSCount = 1, .pStdPPSs = &p};
    VkVideoDecodeH265SessionParametersCreateInfoKHR room = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_SESSION_PARAMETERS_CREATE_INFO_KHR, .maxStdVPSCount = 1, .maxStdSPSCount = 1,
        .maxStdPPSCount = 1, .pParametersAddInfo = &add};
    info->pNext = &room;
    return d->on->vk.CreateVideoSessionParametersKHR(d->on->device, info, NULL, made);
}
static VkVideoSessionParametersKHR find_sets(BWHardwareDecoder *d, const BWPicture *about) {
    const int hevc = d->codec == HEVC; const void *wanted = hevc ? (const void *)&about->hevc : (const void *)&about->avc; size_t size = hevc ? sizeof about->hevc : sizeof about->avc;
    for (int i = 0; i < SETS; ++i) if (d->sets[i].handle && !memcmp(&d->sets[i].from, wanted, size)) return d->sets[i].handle;
    Sets *to = &d->sets[d->next_set]; d->next_set = (d->next_set + 1) % SETS;
    if (to->handle) { wait_until(d, INT64_MAX); d->on->vk.DestroyVideoSessionParametersKHR(d->on->device, to->handle, NULL); }
    to->handle = VK_NULL_HANDLE;
    VkVideoSessionParametersCreateInfoKHR info = {.sType = VK_STRUCTURE_TYPE_VIDEO_SESSION_PARAMETERS_CREATE_INFO_KHR, .videoSession = d->session};
    if ((hevc ? make_hevc : make_avc)(d, about, &info, &to->handle) < 0) to->handle = VK_NULL_HANDLE;
    memcpy(&to->from, wanted, size);
    return to->handle;
}

static size_t next_unit(const BWHardwareDecoder *d, const uint8_t *sample, size_t size, size_t *at) {
    size_t length = 0;
    if (size - *at < (size_t)d->prefix) return 0;
    for (int i = 0; i < d->prefix; ++i) length = length << 8 | sample[(*at)++];
    if (length > size - *at) return 0;
    *at += length;
    return length;
}
static int is_slice(const BWHardwareDecoder *d, uint8_t first) { return d->codec == HEVC ? (first >> 1 & 63) < 32 : (first & 31) == 1 || (first & 31) == 5; }

static VkDeviceSize make_room(const BWHardwareDecoder *d, Job *j, size_t need) {
    VkDeviceSize total = (need + d->alignment - 1) / d->alignment * d->alignment;
    if (total > UINT32_MAX) return 0;
    if (total > j->capacity) {
        drop_buffer(d, j);
        VkBufferCreateInfo info = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .pNext = &d->profile.list, .size = 2 * total, .usage = VK_BUFFER_USAGE_VIDEO_DECODE_SRC_BIT_KHR};
        if (vkCreateBuffer(d->on->device, &info, NULL, &j->buffer) < 0) return 0;
        VkMemoryRequirements require; vkGetBufferMemoryRequirements(d->on->device, j->buffer, &require);
        j->memory = allocate(d->on, &require, VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, 0);
        if (!j->memory || vkBindBufferMemory(d->on->device, j->buffer, j->memory, 0) < 0 ||
            vkMapMemory(d->on->device, j->memory, 0, VK_WHOLE_SIZE, 0, (void **)&j->bytes) < 0) { drop_buffer(d, j); return 0; }
        j->capacity = info.size;
    }
    memset(j->bytes + need, 0, total - need);
    return total;
}

static uint32_t load(const BWHardwareDecoder *d, Job *j, const uint8_t *sample, size_t size, VkDeviceSize *total) {
    size_t at = 0, length, need = 0, to = 0; uint32_t count = 0;
    if (d->codec == VP9) { if ((*total = make_room(d, j, size))) memcpy(j->bytes, sample, size); return *total != 0; }
    while ((length = next_unit(d, sample, size, &at))) if (is_slice(d, sample[at - length])) { need += length + 3; ++count; }
    if (!count || !(*total = make_room(d, j, need))) return 0;
    if (count > j->slice_capacity) {
        uint32_t *more = realloc(j->slices, 2 * count * sizeof *more);
        if (!more) return 0;
        j->slices = more; j->slice_capacity = 2 * count;
    }
    at = 0; count = 0;
    while ((length = next_unit(d, sample, size, &at))) if (is_slice(d, sample[at - length])) {
        j->slices[count++] = (uint32_t)to;
        memcpy(j->bytes + to, (const uint8_t[]){0, 0, 1}, 3); memcpy(j->bytes + to + 3, sample + at - length, length); to += length + 3;
    }
    return count;
}

static int free_layer(const BWHardwareDecoder *d, const BWPicture *about) {
    uint32_t used = 0;
    if (about->count < 0 || about->count > 16 || about->count >= d->layers || about->place > 15) return -1;
    for (int i = 0; i < about->count; ++i) {
        int place = about->references[i].place;
        if (place < 0 || place > 15 || d->layer_of[place] < 0) return -1;
        used |= 1u << d->layer_of[place];
    }
    for (int i = 0; i < d->layers; ++i) if (!(used >> i & 1)) return i;
    return -1;
}
static const VkAccessFlags2 decoding = VK_ACCESS_2_VIDEO_DECODE_READ_BIT_KHR | VK_ACCESS_2_VIDEO_DECODE_WRITE_BIT_KHR;
static void move(const BWHardwareDecoder *d, VkCommandBuffer commands, int layer, VkImageLayout from, VkImageLayout to, VkPipelineStageFlags2 after, VkAccessFlags2 written, VkPipelineStageFlags2 before, VkAccessFlags2 needed) {
    VkImageMemoryBarrier2 barrier = {.sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .srcStageMask = after, .srcAccessMask = written, .dstStageMask = before, .dstAccessMask = needed,
        .oldLayout = from, .newLayout = to, .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .image = d->image,
        .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, (uint32_t)layer, 1}};
    VkDependencyInfo info = {.sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &barrier};
    vkCmdPipelineBarrier2(commands, &info);
}
typedef struct Vp9Info {
    StdVideoVP9ColorConfig color; StdVideoVP9LoopFilter filter; StdVideoVP9Segmentation segments; StdVideoDecodeVP9PictureInfo picture; VkVideoDecodeVP9PictureInfoKHR all;
} Vp9Info;
static void describe_vp9(const BWHardwareDecoder *d, const BWVp9Header *h, Vp9Info *to) {
    to->color = (StdVideoVP9ColorConfig){.flags = {.color_range = h->full != 0}, .BitDepth = (uint8_t)h->depth, .subsampling_x = 1, .subsampling_y = 1, .color_space = (StdVideoVP9ColorSpace)h->space};
    to->filter = (StdVideoVP9LoopFilter){.flags = {.loop_filter_delta_enabled = h->adjust != 0, .loop_filter_delta_update = h->changes != 0}, .loop_filter_level = (uint8_t)h->level,
        .loop_filter_sharpness = (uint8_t)h->sharp, .update_ref_delta = (uint8_t)h->ref_changes, .update_mode_delta = (uint8_t)h->mode_changes};
    for (int i = 0; i < 4; ++i) to->filter.loop_filter_ref_deltas[i] = (int8_t)h->ref_delta[i];
    for (int i = 0; i < 2; ++i) to->filter.loop_filter_mode_deltas[i] = (int8_t)h->mode_delta[i];
    to->segments = (StdVideoVP9Segmentation){.flags = {.segmentation_update_map = h->map != 0, .segmentation_temporal_update = h->temporal != 0, .segmentation_update_data = h->data != 0,
        .segmentation_abs_or_delta_update = h->absolute != 0}};
    memcpy(to->segments.segmentation_tree_probs, h->tree, sizeof h->tree); memcpy(to->segments.segmentation_pred_prob, h->predicted, sizeof h->predicted);
    for (int i = 0; i < 8; ++i) {
        to->segments.FeatureEnabled[i] = (uint8_t)h->enabled[i];
        for (int k = 0; k < 4; ++k) to->segments.FeatureData[i][k] = (int16_t)h->value[4 * i + k];
    }
    to->picture = (StdVideoDecodeVP9PictureInfo){.flags = {.error_resilient_mode = h->resilient != 0, .intra_only = h->intra && !h->key, .allow_high_precision_mv = h->high_motion != 0,
            .refresh_frame_context = h->save != 0, .frame_parallel_decoding_mode = h->parallel != 0, .segmentation_enabled = h->segmented != 0, .show_frame = h->shown != 0,
            .UsePrevFrameMvs = h->motion != 0},
        .profile = (StdVideoVP9Profile)h->profile, .frame_type = h->key ? STD_VIDEO_VP9_FRAME_TYPE_KEY : STD_VIDEO_VP9_FRAME_TYPE_NON_KEY, .frame_context_idx = (uint8_t)h->context,
        .reset_frame_context = (uint8_t)h->reset, .refresh_frame_flags = (uint8_t)h->refresh, .ref_frame_sign_bias_mask = (uint8_t)h->bias,
        .interpolation_filter = (StdVideoVP9InterpolationFilter)h->filter, .base_q_idx = (uint8_t)h->quant, .delta_q_y_dc = (int8_t)h->delta[0], .delta_q_uv_dc = (int8_t)h->delta[1],
        .delta_q_uv_ac = (int8_t)h->delta[2], .tile_cols_log2 = (uint8_t)h->tile_columns, .tile_rows_log2 = (uint8_t)h->tile_rows,
        .pColorConfig = &to->color, .pLoopFilter = &to->filter, .pSegmentation = h->segmented ? &to->segments : NULL};
    to->all = (VkVideoDecodeVP9PictureInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_VP9_PICTURE_INFO_KHR, .pStdPictureInfo = &to->picture,
        .compressedHeaderOffset = (uint32_t)h->second, .tilesOffset = (uint32_t)h->tiles};
    for (int i = 0; i < 3; ++i) to->all.referenceNameSlotIndices[i] = h->names[i] < 0 ? -1 : d->layer_of[h->names[i]];
}

static uint32_t find_references(const BWHardwareDecoder *d, const BWPicture *about, BWReference *found) {
    uint32_t count = 0;
    if (d->codec != VP9) { memcpy(found, about->references, (size_t)about->count * sizeof *found); return (uint32_t)about->count; }
    for (int i = 0; i < 3; ++i) {
        int place = about->vp9.names[i]; uint32_t k = 0;
        while (k < count && found[k].place != place) ++k;
        if (place >= 0 && k == count) found[count++] = (BWReference){.place = place};
    }
    return count;
}
static void record_decoding(const BWHardwareDecoder *d, const Job *j, const BWPicture *about, int layer, VkVideoSessionParametersKHR sets, uint32_t slices, VkDeviceSize size) {
    BWReference references[LAYERS]; const uint32_t count = find_references(d, about, references);
    VkVideoPictureResourceInfoKHR resources[LAYERS]; VkVideoReferenceSlotInfoKHR slots[LAYERS];
    StdVideoDecodeH264ReferenceInfo avc[LAYERS]; VkVideoDecodeH264DpbSlotInfoKHR avc_slots[LAYERS];
    StdVideoDecodeH265ReferenceInfo hevc[LAYERS]; VkVideoDecodeH265DpbSlotInfoKHR hevc_slots[LAYERS];
    for (uint32_t i = 0; i <= count; ++i) {
        const BWReference r = i < count ? references[i] : (BWReference){.order = about->order, .number = about->number}; int at = i < count ? d->layer_of[r.place] : layer;
        resources[i] = (VkVideoPictureResourceInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_PICTURE_RESOURCE_INFO_KHR, .codedExtent = d->sizes[at], .baseArrayLayer = (uint32_t)at, .imageViewBinding = d->view};
        avc[i] = (StdVideoDecodeH264ReferenceInfo){.flags = {.used_for_long_term_reference = r.lasting != 0}, .FrameNum = (uint16_t)r.number, .PicOrderCnt = {r.order, r.order}};
        avc_slots[i] = (VkVideoDecodeH264DpbSlotInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_DPB_SLOT_INFO_KHR, .pStdReferenceInfo = &avc[i]};
        hevc[i] = (StdVideoDecodeH265ReferenceInfo){.flags = {.used_for_long_term_reference = r.lasting != 0}, .PicOrderCntVal = r.order};
        hevc_slots[i] = (VkVideoDecodeH265DpbSlotInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_DPB_SLOT_INFO_KHR, .pStdReferenceInfo = &hevc[i]};
        slots[i] = (VkVideoReferenceSlotInfoKHR){.sType = VK_STRUCTURE_TYPE_VIDEO_REFERENCE_SLOT_INFO_KHR, .pNext = d->codec == AVC ? (void *)&avc_slots[i] : d->codec == HEVC ? (void *)&hevc_slots[i] : NULL,
            .slotIndex = at, .pPictureResource = &resources[i]};
    }
    StdVideoDecodeH264PictureInfo avc_picture = {.flags = {.is_intra = about->intra != 0, .IdrPicFlag = about->idr != 0, .is_reference = about->place >= 0},
        .seq_parameter_set_id = (uint8_t)about->avc.sequence, .pic_parameter_set_id = (uint8_t)about->avc.parameters, .frame_num = (uint16_t)about->number, .idr_pic_id = (uint16_t)about->idr_id,
        .PicOrderCnt = {about->order, about->order}};
    VkVideoDecodeH264PictureInfoKHR avc_info = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H264_PICTURE_INFO_KHR, .pStdPictureInfo = &avc_picture, .sliceCount = slices, .pSliceOffsets = j->slices};
    StdVideoDecodeH265PictureInfo hevc_picture = {.flags = {.IrapPicFlag = about->access != 0, .IdrPicFlag = about->idr != 0, .IsReference = 1, .short_term_ref_pic_set_sps_flag = about->set_known != 0},
        .sps_video_parameter_set_id = (uint8_t)about->hevc.video, .pps_seq_parameter_set_id = (uint8_t)about->hevc.sequence, .pps_pic_parameter_set_id = (uint8_t)about->hevc.parameters,
        .NumDeltaPocsOfRefRpsIdx = (uint8_t)about->set_prior, .PicOrderCntVal = about->order, .NumBitsForSTRefPicSetInSlice = (uint16_t)about->set_bits};
    uint8_t *const lists[3] = {hevc_picture.RefPicSetStCurrBefore, hevc_picture.RefPicSetStCurrAfter, hevc_picture.RefPicSetLtCurr};
    for (int i = 0; i < 3; ++i) for (int k = 0; k < 8; ++k) {
        int place = about->lists[i][k];
        lists[i][k] = d->codec == HEVC && place >= 0 && place < 16 ? (uint8_t)d->layer_of[place] : 0xff;
    }
    VkVideoDecodeH265PictureInfoKHR hevc_info = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_H265_PICTURE_INFO_KHR, .pStdPictureInfo = &hevc_picture, .sliceSegmentCount = slices, .pSliceSegmentOffsets = j->slices};
    Vp9Info vp9;
    if (d->codec == VP9) describe_vp9(d, &about->vp9, &vp9);
    VkVideoReferenceSlotInfoKHR setup = slots[count];
    slots[count].slotIndex = -1;
    VkVideoBeginCodingInfoKHR begin = {.sType = VK_STRUCTURE_TYPE_VIDEO_BEGIN_CODING_INFO_KHR, .videoSession = d->session, .videoSessionParameters = sets, .referenceSlotCount = count + 1, .pReferenceSlots = slots};
    VkVideoCodingControlInfoKHR reset = {.sType = VK_STRUCTURE_TYPE_VIDEO_CODING_CONTROL_INFO_KHR, .flags = VK_VIDEO_CODING_CONTROL_RESET_BIT_KHR};
    VkVideoDecodeInfoKHR decode = {.sType = VK_STRUCTURE_TYPE_VIDEO_DECODE_INFO_KHR, .pNext = d->codec == AVC ? (void *)&avc_info : d->codec == HEVC ? (void *)&hevc_info : (void *)&vp9.all,
        .srcBuffer = j->buffer, .srcBufferRange = size, .dstPictureResource = resources[count], .pSetupReferenceSlot = &setup, .referenceSlotCount = count, .pReferenceSlots = slots};
    VkVideoEndCodingInfoKHR end = {.sType = VK_STRUCTURE_TYPE_VIDEO_END_CODING_INFO_KHR};
    if (j->query) vkCmdResetQueryPool(j->commands, j->query, 0, 1);
    // Whatever was in the layer may still be copied.
    move(d, j->commands, layer, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_VIDEO_DECODE_DPB_KHR, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, 0, VK_PIPELINE_STAGE_2_VIDEO_DECODE_BIT_KHR, decoding);
    d->on->vk.CmdBeginVideoCodingKHR(j->commands, &begin);
    if (!d->ready) d->on->vk.CmdControlVideoCodingKHR(j->commands, &reset);
    if (j->query) vkCmdBeginQuery(j->commands, j->query, 0, 0);
    d->on->vk.CmdDecodeVideoKHR(j->commands, &decode);
    if (j->query) vkCmdEndQuery(j->commands, j->query, 0);
    d->on->vk.CmdEndVideoCodingKHR(j->commands, &end);
}

static int record(const BWHardwareDecoder *d, const Job *j, const BWPicture *about, int layer, VkVideoSessionParametersKHR sets, uint32_t slices, VkDeviceSize size, const BWSharedPicture *to) {
    VkCommandBufferBeginInfo start = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    const VkImageLayout stay = VK_IMAGE_LAYOUT_VIDEO_DECODE_DPB_KHR, read = VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL;
    const VkPipelineStageFlags2 decoder = VK_PIPELINE_STAGE_2_VIDEO_DECODE_BIT_KHR, copy = VK_PIPELINE_STAGE_2_COPY_BIT; const VkAccessFlags2 written = VK_ACCESS_2_VIDEO_DECODE_WRITE_BIT_KHR;
    if (vkResetCommandPool(d->on->device, j->pool, 0) < 0 || vkBeginCommandBuffer(j->commands, &start) < 0) return 0;
    if (about->again < 0) record_decoding(d, j, about, layer, sets, slices, size);
    if (to) {
        move(d, j->commands, layer, stay, read, decoder, written, copy, VK_ACCESS_2_TRANSFER_READ_BIT);
        bw_slots_copy(&d->slots, j->commands, &d->image, 1, (uint32_t)layer, to, about->area);
        move(d, j->commands, layer, read, stay, copy, 0, decoder, decoding);
    } else move(d, j->commands, layer, stay, stay, decoder, written, decoder, decoding);
    return vkEndCommandBuffer(j->commands) >= 0;
}
static int run(BWHardwareDecoder *d, Job *j) {
    VkCommandBufferSubmitInfo commands = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = j->commands};
    VkSubmitInfo2 info = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2, .commandBufferInfoCount = 1, .pCommandBufferInfos = &commands};
    vkResetFences(d->on->device, 1, &j->fence);
    pthread_mutex_lock(&d->on->lock);
    j->running = vkQueueSubmit2(d->on->queue, 1, &info, j->fence) >= 0;
    pthread_mutex_unlock(&d->on->lock);
    if (j->running) d->ready = 1; else lose(d);
    return j->running;
}
static int32_t describe(BWDecodedFrame *picture, BWSharedPicture *p) {
    int bytes = picture->deep ? 2 : 1; size_t w = (size_t)picture->width, h = (size_t)picture->height;
    if (!p || p->pairs < w * h * (size_t)bytes || p->size < p->pairs + (w + 1) / 2 * ((h + 1) / 2) * 2 * (size_t)bytes) return -EINVAL;
    picture->surface = bw_hardware_keep(p);
    picture->data[0] = p->data; picture->data[1] = p->data + p->pairs;
    picture->linesize[0] = picture->width * bytes; picture->linesize[1] = (picture->width + 1) / 2 * 2 * bytes;
    return 0;
}

static VkExtent2D size_of(const BWHardwareDecoder *d, const BWPicture *about) {
    const BWVp9Header *v = &about->vp9; const uint32_t most_w = d->coded.width, most_h = d->coded.height;
    VkExtent2D size = d->codec == AVC ? (VkExtent2D){(uint32_t)about->avc.columns * 16, (uint32_t)about->avc.rows * 16} :
        d->codec == HEVC ? (VkExtent2D){(uint32_t)about->hevc.width, (uint32_t)about->hevc.height} : (VkExtent2D){(uint32_t)v->width, (uint32_t)v->height};
    int good = d->codec != VP9 ? size.width == most_w && size.height == most_h :
        v->depth == (d->deep ? 10 : 8) && v->profile == (d->deep ? 2 : 0) && size.width >= d->least.width && size.height >= d->least.height && size.width <= most_w && size.height <= most_h;
    return good ? size : (VkExtent2D){0, 0};
}
int32_t bw_hardware_decoder_decode(BWHardwareDecoder *d, const uint8_t *sample, int64_t size, const BWPicture *about, BWDecodedFrame *picture) {
    bw_frame_clear(picture);
    if (d->failed || !about || size < 1 || about->again > 15) return -EINVAL;
    const int32_t *area = about->area; const int again = about->again >= 0; int layer = again ? d->layer_of[about->again] : free_layer(d, about);
    if (layer < 0) return -EINVAL;
    const VkExtent2D whole = again ? d->sizes[layer] : size_of(d, about); VkDeviceSize total = 0; uint32_t slices = 0;
    if (area[0] < 0 || area[1] < 0 || area[0] % 2 || area[1] % 2 || area[2] < 1 || area[3] < 1 || area[2] > (int32_t)whole.width - area[0] || area[3] > (int32_t)whole.height - area[1]) return -EINVAL;
    VkVideoSessionParametersKHR sets = d->codec == VP9 ? VK_NULL_HANDLE : find_sets(d, about); Job *j = &d->jobs[d->number % JOBS];
    wait_until(d, d->number - JOBS);
    if (!again) slices = load(d, j, sample, (size_t)size, &total);
    BWSharedPicture *to = about->hidden ? NULL : bw_slots_take(&d->slots, area, d->deep ? 2 : 1);
    if ((!sets && d->codec != VP9) || (!slices && !again) || (!to && !about->hidden) || d->failed) return -EIO;
    if (!again) {
        for (int i = 0; i < 16; ++i) if (d->layer_of[i] == layer) d->layer_of[i] = -1;
        d->sizes[layer] = whole;
    }
    j->asked = !again && j->query;
    if (!record(d, j, about, layer, sets, slices, total, to) || !run(d, j)) return -EIO;
    if (!again && !about->count) d->start = d->number;
    d->starts[d->number % PAST] = d->start; j->number = d->number++;
    if (!again && about->place >= 0) d->layer_of[about->place] = layer;
    if (!to) return 0;
    picture->deep = d->deep; picture->width = area[2]; picture->height = area[3];
    picture->number = j->number;
    return describe(picture, to);
}
int32_t bw_hardware_decoder_finish(BWHardwareDecoder *d, const BWDecodedFrame *picture) {
    int64_t number = picture->number;
    wait_until(d, number);
    for (int64_t i = number; i >= 0 && i > number - PAST && i >= d->starts[number % PAST]; --i) if (d->bad[i % PAST]) return -EBADMSG;
    return d->failed ? -EIO : 0;
}
int32_t bw_hardware_decoder_map(BWDecodedFrame *to, const BWDecodedFrame *picture) {
    bw_frame_clear(to);
    to->deep = picture->deep; to->width = picture->width; to->height = picture->height;
    return describe(to, picture->surface);
}
