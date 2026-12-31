#define _GNU_SOURCE
#define VK_USE_PLATFORM_WAYLAND_KHR
#include "gpu.h"
#include "hook.h"
#include "shared_picture.h"
#include "vulkan_instance.h"
#include "../blue_noise.h"
#include "../render_profile.h"
#include "../video_plane.h"
#include "video_spirv.h"
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vulkan/vulkan.h>

#define fail bw_linux_fail
#define COUNT(a) ((int)(sizeof(a) / sizeof *(a)))
enum { FRAMES = 2, CAPTURE = FRAMES, UPLOADS = 3, IMPORTS = 32, HELPERS = 2, MAX_IMAGES = 16, MAX_SIZE = 16384, PASSES = 32, LEVELS = 7, HISTOGRAM = 4096,
       ARGUMENT = 256, QUERIES = 2 * BW_RENDER_PROFILE_SLOTS + 2 };

typedef struct { VkImage image; VkDeviceMemory memory; VkImageView view; VkFormat format; int width, height, ready, second; VkDeviceSize bytes; } Image;
typedef struct { VkBuffer buffer; VkDeviceMemory memory; VkDeviceAddress address; uint8_t *data; size_t size; VkDeviceSize bytes; uint64_t used; } Block;
typedef struct { uint64_t serial; Image image; Block block; VkPipeline pipeline; VkShaderModule module; } Trash;
typedef struct { uint32_t binding; const Image *image; int pixels; } Texture;
typedef struct { BWSharedPicture *picture; VkBuffer buffer; VkDeviceMemory memory; VkDeviceAddress address; uint64_t used; int held; } Import;
typedef struct {
    VkCommandPool pool; VkCommandBuffer commands; VkDescriptorPool descriptors; VkQueryPool queries; VkSemaphore acquired;
    Block arguments, masks[3], peak; uint64_t versions[3];
    size_t argument_end;
    uint64_t serial, epoch, hdr_generation; int measured; double submitted; BWPresentation result;
    int pass_count, pass_slots[BW_RENDER_PROFILE_SLOTS]; BWRenderPassStats passes[BW_RENDER_PROFILE_SLOTS];
} Frame;
typedef struct {
    BWShaderStage stage; BWShaderAux aux; VkShaderModule module; VkPipeline pipeline; uint32_t local[2]; int compute;
    hook_Main_HookParameters parameters; char *path;
} Hook;
typedef struct { Hook items[BW_MAX_SHADER_HOOKS]; int count; } Hooks;
struct BWGpu {
    VkInstance instance; VkSurfaceKHR surface; VkPhysicalDevice physical; VkDevice device; VkQueue queue; uint32_t family;
    VkPhysicalDeviceMemoryProperties memory; char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE]; double tick; int timestamps, integrated, copies;
    VkSwapchainKHR swapchain; Image targets[MAX_IMAGES]; VkSemaphore finished[MAX_IMAGES]; uint32_t target_count; BWExtent target_size;
    int reserved, outdated; double rebuilt;
    Image offscreen;
    VkSampler linear, nearest; VkDescriptorSetLayout set; VkPipelineLayout drawing, computing;
    VkPipeline pipelines[video_entry_count]; uint32_t histogram_local[2];
    // Pipelines are prepared ahead by other threads, which own PIPELINES[i] while MAKING[i].
    pthread_mutex_t lock; pthread_cond_t made; pthread_t helpers[HELPERS]; int helper_count, next_ahead, closing; uint8_t making[video_entry_count];
    VkSemaphore timeline; uint64_t serial; Trash *trash; int trash_count, trash_room;
    Frame frames[FRAMES + 1], *frame; int head, pending, frame_limit; uint64_t epoch;
    int broken, dead; char dead_text[512];
    VkDeviceSize image_bytes, block_bytes;
    Import imports[IMPORTS]; int import, pairs; PFN_vkGetMemoryHostPointerPropertiesEXT describe_host;
    Block uploads[UPLOADS]; int upload; size_t plane_offset[3]; YugoView planes[3]; video_Main_ColorParameters color; int has_video;
    double pts; uint32_t picture;
    Image unpacked[3], debanded[3], linear_light, steps[PASSES], hook_images[BW_MAX_SHADER_HOOKS], composition, graded, *processed;
    int source_dirty, color_dirty, video_dirty, inverse_sigmoid;
    BWRenderPass plan[PASSES]; int plan_count, planned; Block weights; int32_t weight_count;
    int hdr_screen; PFN_vkSetHdrMetadataEXT set_light; BWHdrMetadata light; VkHdrMetadataEXT described;
    BWQualityOptions quality; int32_t dither; int deband; Block blue_noise;
    video_Main_ToneParameters tone; int32_t peak_source;
    int adaptive, hdr_dirty, history_valid, history; Image levels[LEVELS], histories[2], bins; uint64_t hdr_generation; double hdr_pts; float reported_peak;
    Block histogram, compute_input, compute_output;
    Image lut; Block lut_data; int has_lut, lut_enabled; video_Main_LutParameters lut_parameters;
    Hooks hooks; int hooks_enabled;
    pthread_t loader; int loading; _Atomic int loaded; Hooks replacement; int load_failed; char load_error[512];
    double speed;
    BWRenderStats stats; int profiling; BWRenderPassStats profile[BW_RENDER_PROFILE_SLOTS];
};
static double seconds(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec / 1e9; }
static void timed(BWStageTiming *stage, double started) {
    double spent = seconds() - started;
    ++stage->samples; stage->seconds += spent; stage->max_seconds = fmax(stage->max_seconds, spent);
}
static int32_t check(VkResult result, const char *what) {
    if (result >= 0) return 0;
    char text[256]; snprintf(text, sizeof text, "%s failed (Vulkan error %d)", what, result);
    return fail(text);
}

static void broken(BWGpu *g, const char *message) { if (!g->broken) { g->broken = 1; fail(message); } }

static int32_t allocate(BWGpu *g, VkMemoryRequirements need, const VkMemoryPropertyFlags *wanted, int choices, int address, VkDeviceMemory *memory) {
    for (int i = 0; i < choices; ++i)
        for (uint32_t type = 0; type < g->memory.memoryTypeCount; ++type) {
            if (!(need.memoryTypeBits >> type & 1) || (g->memory.memoryTypes[type].propertyFlags & wanted[i]) != wanted[i]) continue;
            VkMemoryAllocateFlagsInfo flags = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO, .flags = VK_MEMORY_ALLOCATE_DEVICE_ADDRESS_BIT};
            VkMemoryAllocateInfo info = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .pNext = address ? &flags : NULL,
                .allocationSize = need.size, .memoryTypeIndex = type};
            if (vkAllocateMemory(g->device, &info, NULL, memory) == VK_SUCCESS) return 0;
        }
    return fail("The graphics device has no memory left");
}
static void destroy_image(BWGpu *g, Image *image) {
    vkDestroyImageView(g->device, image->view, NULL);
    if (image->memory) { vkDestroyImage(g->device, image->image, NULL); vkFreeMemory(g->device, image->memory, NULL); g->image_bytes -= image->bytes; }
    *image = (Image){0};
}
static void destroy_block(BWGpu *g, Block *block) {
    vkDestroyBuffer(g->device, block->buffer, NULL);
    if (block->memory) { vkFreeMemory(g->device, block->memory, NULL); g->block_bytes -= block->bytes; }
    *block = (Block){0};
}
static void empty_trash(BWGpu *g, uint64_t done) {
    int kept = 0;
    for (int i = 0; i < g->trash_count; ++i) {
        Trash *t = &g->trash[i];
        if (t->serial > done) { g->trash[kept++] = *t; continue; }
        destroy_image(g, &t->image); destroy_block(g, &t->block);
        vkDestroyPipeline(g->device, t->pipeline, NULL); vkDestroyShaderModule(g->device, t->module, NULL);
    }
    g->trash_count = kept;
}
static uint64_t finished(BWGpu *g) { uint64_t value = 0; vkGetSemaphoreCounterValue(g->device, g->timeline, &value); return value; }
static void discard(BWGpu *g, Trash item) {
    if (!item.image.image && !item.block.buffer && !item.pipeline && !item.module) return;
    if (g->trash_count == g->trash_room) {
        int room = g->trash_room * 2 + 64; Trash *more = realloc(g->trash, (size_t)room * sizeof *more);
        if (!more) { vkDeviceWaitIdle(g->device); empty_trash(g, UINT64_MAX); more = g->trash; room = g->trash_room; }
        g->trash = more; g->trash_room = room;
        if (!room) return; // A leak here is safer than freeing memory the GPU might still read.
    }
    item.serial = g->serial + 1; g->trash[g->trash_count++] = item; // The frame being recorded may use it too.
}
static void drop_image(BWGpu *g, Image *image) { discard(g, (Trash){.image = *image}); *image = (Image){0}; }
static void drop_block(BWGpu *g, Block *block) { discard(g, (Trash){.block = *block}); *block = (Block){0}; }
static int32_t make_view(BWGpu *g, Image *image) {
    VkImageViewCreateInfo info = {.sType = VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .image = image->image, .viewType = VK_IMAGE_VIEW_TYPE_2D,
        .format = image->format, .components.r = image->second ? VK_COMPONENT_SWIZZLE_G : VK_COMPONENT_SWIZZLE_IDENTITY, .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1}};
    return check(vkCreateImageView(g->device, &info, NULL, &image->view), "Creating an image view");
}

static int32_t fit_channel(BWGpu *g, Image *image, int width, int height, VkFormat format, int second) {
    if (image->image && image->width == width && image->height == height && image->format == format && image->second == second) return 0;
    drop_image(g, image);
    Image made = {.format = format, .width = width, .height = height, .second = second};
    VkImageCreateInfo info = {.sType = VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .imageType = VK_IMAGE_TYPE_2D, .format = format,
        .extent = {(uint32_t)width, (uint32_t)height, 1}, .mipLevels = 1, .arrayLayers = 1, .samples = VK_SAMPLE_COUNT_1_BIT,
        .usage = VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT};
    if (check(vkCreateImage(g->device, &info, NULL, &made.image), "Creating an image") < 0) return BW_FAILED;
    VkMemoryRequirements need; vkGetImageMemoryRequirements(g->device, made.image, &need);
    const VkMemoryPropertyFlags wanted[] = {VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 0};
    if (allocate(g, need, wanted, COUNT(wanted), 0, &made.memory) < 0) { vkDestroyImage(g->device, made.image, NULL); return BW_FAILED; }
    made.bytes = need.size; g->image_bytes += need.size;
    if (check(vkBindImageMemory(g->device, made.image, made.memory, 0), "Binding an image") < 0 || make_view(g, &made) < 0) { destroy_image(g, &made); return BW_FAILED; }
    *image = made;
    return 0;
}
static int32_t fit(BWGpu *g, Image *image, int width, int height, VkFormat format) { return fit_channel(g, image, width, height, format, 0); }

typedef enum { WRITE, READ, LOCAL } Access;
static int32_t reserve(BWGpu *g, Block *block, size_t size, Access access) {
    if (block->buffer && block->size >= size) return 0;
    drop_block(g, block);
    Block made = {.size = size};
    VkBufferCreateInfo info = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = size,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT | VK_BUFFER_USAGE_TRANSFER_DST_BIT};
    if (check(vkCreateBuffer(g->device, &info, NULL, &made.buffer), "Creating a buffer") < 0) return BW_FAILED;
    VkMemoryRequirements need; vkGetBufferMemoryRequirements(g->device, made.buffer, &need);
    const VkMemoryPropertyFlags host = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT;
    const VkMemoryPropertyFlags wanted[3][2] = {{host | VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, host},
        {host | VK_MEMORY_PROPERTY_HOST_CACHED_BIT, host}, {VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, 0}};
    if (allocate(g, need, wanted[access], 2, 1, &made.memory) < 0) { vkDestroyBuffer(g->device, made.buffer, NULL); return BW_FAILED; }
    made.bytes = need.size; g->block_bytes += need.size;
    if (check(vkBindBufferMemory(g->device, made.buffer, made.memory, 0), "Binding a buffer") < 0 ||
        (access != LOCAL && check(vkMapMemory(g->device, made.memory, 0, VK_WHOLE_SIZE, 0, (void **)&made.data), "Mapping a buffer") < 0)) {
        destroy_block(g, &made); return BW_FAILED;
    }
    made.address = vkGetBufferDeviceAddress(g->device, &(VkBufferDeviceAddressInfo){.sType = VK_STRUCTURE_TYPE_BUFFER_DEVICE_ADDRESS_INFO, .buffer = made.buffer});
    *block = made;
    return 0;
}

// HDR screens. The window's output is then PQ, in which the desktop's white has 203 nits (BT.2408).
#define HDR_FORMAT VK_FORMAT_A2B10G10R10_UNORM_PACK32
enum { OUTPUT_PQ = 3 };
static const float HDR_VIDEO = 100, HDR_WHITE = 203;

static VkFormat output_of(uint32_t entry) {
    switch (entry) {
    case video_Main_video_plane: case video_Main_video_pair_plane: case video_Main_video_deband_plane: return VK_FORMAT_R32_SFLOAT;
    case video_Main_hdr_measure: case video_Main_hdr_reduce: case video_Main_hdr_adapt: case video_Main_hdr_percentile: return VK_FORMAT_R32G32B32A32_SFLOAT;
    case video_Main_hdr_bins: return VK_FORMAT_R16G16B16A16_UNORM;
    case video_Main_video_output: case video_Main_video_output_blue: return VK_FORMAT_B8G8R8A8_UNORM;
    case video_Main_video_output_pq: return HDR_FORMAT;
    default: return VK_FORMAT_R16G16B16A16_SFLOAT;
    }
}

static VkShaderModule load(BWGpu *g, const char *symbol) {
    VkShaderModule module = VK_NULL_HANDLE; int i = 0;
    while (i < COUNT(bw_shaders) - 1 && strcmp(bw_shaders[i].symbol, symbol)) ++i;
    VkShaderModuleCreateInfo info = {.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = bw_shaders[i].bytes, .pCode = bw_shaders[i].code};
    check(vkCreateShaderModule(g->device, &info, NULL, &module), "Loading a shader");
    return module;
}
static VkPipeline make_drawing(BWGpu *g, const VkShaderModule modules[2], const char *vertex, const char *fragment, VkFormat format, int blend) {
    VkPipelineShaderStageCreateInfo stages[2] = {
        {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_VERTEX_BIT, .module = modules[0], .pName = vertex},
        {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_FRAGMENT_BIT, .module = modules[1], .pName = fragment}};
    VkPipelineVertexInputStateCreateInfo input = {.sType = VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO};
    VkPipelineInputAssemblyStateCreateInfo assembly = {.sType = VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO, .topology = VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP};
    VkPipelineViewportStateCreateInfo viewport = {.sType = VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO, .viewportCount = 1, .scissorCount = 1};
    VkPipelineRasterizationStateCreateInfo raster = {.sType = VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO, .lineWidth = 1};
    VkPipelineMultisampleStateCreateInfo samples = {.sType = VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO, .rasterizationSamples = VK_SAMPLE_COUNT_1_BIT};
    VkPipelineColorBlendAttachmentState mixing = {.blendEnable = blend != 0, .srcColorBlendFactor = VK_BLEND_FACTOR_SRC_ALPHA,
        .dstColorBlendFactor = VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, .srcAlphaBlendFactor = VK_BLEND_FACTOR_ONE,
        .dstAlphaBlendFactor = VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA, .colorWriteMask = 15};
    VkPipelineColorBlendStateCreateInfo colors = {.sType = VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO, .attachmentCount = 1, .pAttachments = &mixing};
    const VkDynamicState varying[] = {VK_DYNAMIC_STATE_VIEWPORT, VK_DYNAMIC_STATE_SCISSOR};
    VkPipelineDynamicStateCreateInfo dynamic = {.sType = VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO, .dynamicStateCount = 2, .pDynamicStates = varying};
    VkPipelineRenderingCreateInfo target = {.sType = VK_STRUCTURE_TYPE_PIPELINE_RENDERING_CREATE_INFO, .colorAttachmentCount = 1, .pColorAttachmentFormats = &format};
    VkGraphicsPipelineCreateInfo info = {.sType = VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO, .pNext = &target, .stageCount = 2, .pStages = stages,
        .pVertexInputState = &input, .pInputAssemblyState = &assembly, .pViewportState = &viewport, .pRasterizationState = &raster,
        .pMultisampleState = &samples, .pColorBlendState = &colors, .pDynamicState = &dynamic, .layout = g->drawing};
    VkPipeline made = VK_NULL_HANDLE;
    check(vkCreateGraphicsPipelines(g->device, VK_NULL_HANDLE, 1, &info, NULL, &made), "Preparing a shader");
    return made;
}
static VkPipeline make_entry(BWGpu *g, uint32_t entry) {
    int subtitle = entry == video_Main_subtitle_color || entry == video_Main_osd_text_color, shape = entry == video_Main_osd_color;
    uint32_t vertex = shape ? video_Main_osd_corner : subtitle ? video_Main_subtitle_corner : video_Main_video_corner;
    const VkShaderModule modules[] = {load(g, video_entries[vertex].symbol), load(g, video_entries[entry].symbol)};
    VkPipeline made = VK_NULL_HANDLE;
    if (modules[0] && modules[1]) made = make_drawing(g, modules, video_entries[vertex].symbol, video_entries[entry].symbol, output_of(entry), subtitle || shape);
    for (int i = 0; i < 2; ++i) vkDestroyShaderModule(g->device, modules[i], NULL);
    return made;
}
static VkPipeline drawing(BWGpu *g, uint32_t entry) {
    pthread_mutex_lock(&g->lock);
    while (g->making[entry]) pthread_cond_wait(&g->made, &g->lock);
    VkPipeline ready = g->pipelines[entry];
    if (!ready) {
        g->making[entry] = 1; pthread_mutex_unlock(&g->lock);
        ready = make_entry(g, entry);
        pthread_mutex_lock(&g->lock);
        g->pipelines[entry] = ready; g->making[entry] = 0; pthread_cond_broadcast(&g->made);
    }
    pthread_mutex_unlock(&g->lock);
    return ready;
}

static const uint32_t ahead[] = {video_Main_video_color_direct, video_Main_video_output, video_Main_video_plane, video_Main_video_pair_plane, video_Main_video_scale, video_Main_video_copy,
    video_Main_video_filter2, video_Main_video_filter, video_Main_osd_color, video_Main_osd_text_color, video_Main_video_tone_adaptive, video_Main_hdr_measure,
    video_Main_hdr_reduce, video_Main_hdr_adapt, video_Main_subtitle_color, video_Main_video_ewa2, video_Main_video_ewa, video_Main_video_sigmoid,
    video_Main_video_color_debanded, video_Main_video_deband_plane, video_Main_video_lut, video_Main_video_tone, video_Main_video_output_blue};
static void *prepare_ahead(void *data) {
    BWGpu *g = data;
    for (;;) {
        pthread_mutex_lock(&g->lock);
        int i = g->closing ? COUNT(ahead) : g->next_ahead++;
        pthread_mutex_unlock(&g->lock);
        if (i >= COUNT(ahead)) return NULL;
        drawing(g, ahead[i]);
    }
}
static VkPipeline make_computing(BWGpu *g, VkShaderModule module, const char *symbol, const uint32_t local[2]) {
    const uint32_t sizes[3] = {local[0], local[1], 1};
    const VkSpecializationMapEntry places[] = {{video_LOCAL_SIZE_X_ID, 0, 4}, {video_LOCAL_SIZE_Y_ID, 4, 4}, {video_LOCAL_SIZE_Z_ID, 8, 4}};
    VkSpecializationInfo constants = {3, places, sizeof sizes, sizes};
    VkComputePipelineCreateInfo info = {.sType = VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .layout = g->computing,
        .stage = {.sType = VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = module, .pName = symbol, .pSpecializationInfo = &constants}};
    VkPipeline made = VK_NULL_HANDLE;
    check(vkCreateComputePipelines(g->device, VK_NULL_HANDLE, 1, &info, NULL, &made), "Preparing a compute shader");
    return made;
}

static VkDeviceAddress put(BWGpu *g, const void *data, size_t size) {
    Frame *f = g->frame;
    if (f->argument_end + size > f->arguments.size) { broken(g, "Too many shader arguments"); return 0; }
    VkDeviceAddress at = f->arguments.address + f->argument_end;
    memcpy(f->arguments.data + f->argument_end, data, size);
    f->argument_end = (f->argument_end + size + 15) & ~(size_t)15;
    return at;
}
static const VkPipelineStageFlags2 READERS = VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT | VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT | VK_PIPELINE_STAGE_2_TRANSFER_BIT;
static void change(BWGpu *g, const Image *image, VkImageLayout from, VkImageLayout to, VkPipelineStageFlags2 after, VkAccessFlags2 written,
                   VkPipelineStageFlags2 before, VkAccessFlags2 used) {
    VkImageMemoryBarrier2 barrier = {.sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .srcStageMask = after, .srcAccessMask = written,
        .dstStageMask = before, .dstAccessMask = used, .oldLayout = from, .newLayout = to, .srcQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED,
        .dstQueueFamilyIndex = VK_QUEUE_FAMILY_IGNORED, .image = image->image, .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1}};
    vkCmdPipelineBarrier2(g->frame->commands, &(VkDependencyInfo){.sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &barrier});
}
static void wait_memory(BWGpu *g, VkPipelineStageFlags2 after, VkAccessFlags2 written, VkPipelineStageFlags2 before, VkAccessFlags2 used) {
    VkMemoryBarrier2 barrier = {.sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER_2, .srcStageMask = after, .srcAccessMask = written, .dstStageMask = before, .dstAccessMask = used};
    vkCmdPipelineBarrier2(g->frame->commands, &(VkDependencyInfo){.sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .memoryBarrierCount = 1, .pMemoryBarriers = &barrier});
}
static void mark(BWGpu *g, uint32_t query) {
    if (g->timestamps) vkCmdWriteTimestamp2(g->frame->commands, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, g->frame->queries, query);
}
static void viewport(BWGpu *g, double x, double y, double width, double height) {
    // Yugo's clip space points up, as Metal's does.
    vkCmdSetViewport(g->frame->commands, 0, 1, &(VkViewport){(float)x, (float)(y + height), (float)width, -(float)height, 0, 1});
}
static void time_from(BWGpu *g, const Image *target, int slot, int kind, int axis) {
    Frame *f = g->frame;
    ++g->stats.passes;
    if (!g->profiling || f->pass_count >= BW_RENDER_PROFILE_SLOTS) return;
    mark(g, 2 + 2 * (uint32_t)f->pass_count);
    f->pass_slots[f->pass_count] = slot;
    f->passes[f->pass_count] = (BWRenderPassStats){.kind = kind, .axis = axis, .width = target->width, .height = target->height};
}
static void time_to(BWGpu *g) {
    Frame *f = g->frame;
    if (g->profiling && f->pass_count < BW_RENDER_PROFILE_SLOTS) mark(g, 3 + 2 * (uint32_t)f->pass_count++);
}
static void begin(BWGpu *g, const Image *target, int slot, int kind, int axis) {
    Frame *f = g->frame;
    time_from(g, target, slot, kind, axis);
    // Its old contents are not needed, but earlier passes may still be reading them.
    change(g, target, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL,
        READERS | VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, 0,
        VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT | VK_ACCESS_2_COLOR_ATTACHMENT_READ_BIT);
    VkRenderingAttachmentInfo color = {.sType = VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO, .imageView = target->view,
        .imageLayout = VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, .loadOp = VK_ATTACHMENT_LOAD_OP_CLEAR, .storeOp = VK_ATTACHMENT_STORE_OP_STORE,
        .clearValue = {{{0, 0, 0, 1}}}};
    VkRect2D area = {{0, 0}, {(uint32_t)target->width, (uint32_t)target->height}};
    vkCmdBeginRendering(f->commands, &(VkRenderingInfo){.sType = VK_STRUCTURE_TYPE_RENDERING_INFO, .renderArea = area, .layerCount = 1, .colorAttachmentCount = 1, .pColorAttachments = &color});
    vkCmdSetScissor(f->commands, 0, 1, &area);
    viewport(g, 0, 0, target->width, target->height);
}
static void end(BWGpu *g, const Image *target, VkImageLayout next) {
    vkCmdEndRendering(g->frame->commands);
    int shown = next == VK_IMAGE_LAYOUT_PRESENT_SRC_KHR;
    change(g, target, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, next, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT,
        shown ? VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT : READERS, shown ? 0 : VK_ACCESS_2_SHADER_SAMPLED_READ_BIT | VK_ACCESS_2_TRANSFER_READ_BIT);
    time_to(g);
}
static void bind_textures(BWGpu *g, const Texture *textures, int count) {
    if (!count) return;
    VkDescriptorSet set;
    VkDescriptorSetAllocateInfo info = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_ALLOCATE_INFO, .descriptorPool = g->frame->descriptors, .descriptorSetCount = 1, .pSetLayouts = &g->set};
    if (vkAllocateDescriptorSets(g->device, &info, &set) < 0) { broken(g, "Too many shader passes"); return; }
    VkDescriptorImageInfo views[3]; VkWriteDescriptorSet writes[3];
    for (int i = 0; i < count; ++i) {
        const Image *image = textures[i].image;
        int plain = textures[i].pixels || image->format == VK_FORMAT_R32G32B32A32_SFLOAT;
        views[i] = (VkDescriptorImageInfo){plain ? g->nearest : g->linear, image->view, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL};
        writes[i] = (VkWriteDescriptorSet){.sType = VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstSet = set, .dstBinding = textures[i].binding,
            .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, .pImageInfo = &views[i]};
    }
    vkUpdateDescriptorSets(g->device, (uint32_t)count, writes, 0, NULL);
    vkCmdBindDescriptorSets(g->frame->commands, VK_PIPELINE_BIND_POINT_GRAPHICS, g->drawing, video_TEXTURE_SET, 1, &set, 0, NULL);
}
static void point_to(BWGpu *g, VkShaderStageFlags stage, uint32_t offset, const void *arguments, size_t size) {
    VkDeviceAddress at = put(g, arguments, size);
    vkCmdPushConstants(g->frame->commands, g->drawing, stage, offset, sizeof at, &at);
}
_Static_assert(video_Main_subtitle_corner_ARGUMENT_ADDRESS_OFFSET == 0 && video_Main_video_scale_ARGUMENT_ADDRESS_OFFSET == 8 &&
    video_Main_hdr_histogram_ARGUMENT_ADDRESS_OFFSET == 0 && hook_Main_hook_fragment_ARGUMENT_ADDRESS_OFFSET == 8, "argument addresses");
static void draw_with(BWGpu *g, VkPipeline pipeline, const void *arguments, size_t size, const Texture *textures, int count) {
    if (!pipeline) { g->broken = 1; return; }
    vkCmdBindPipeline(g->frame->commands, VK_PIPELINE_BIND_POINT_GRAPHICS, pipeline);
    bind_textures(g, textures, count);
    point_to(g, VK_SHADER_STAGE_FRAGMENT_BIT, 8, arguments, size);
    vkCmdDraw(g->frame->commands, 4, 1, 0, 0);
}
#define TEXTURE(entry, field, picture) {video_Main_##entry##_##field##_BINDING, picture, 0}
#define PIXELS(entry, field, picture) {video_Main_##entry##_##field##_BINDING, picture, 1}
#define TEXTURES(...) (const Texture[]){__VA_ARGS__}, COUNT(((const Texture[]){__VA_ARGS__}))
#define VIEW(picture) {0, (uint32_t)(picture)->width, (uint32_t)(picture)->height}
#define PASS(target, slot, kind, axis, entry, arguments, ...) do { \
        begin(g, target, slot, kind, axis); \
        draw_with(g, drawing(g, video_Main_##entry), arguments, sizeof *(arguments), TEXTURES(__VA_ARGS__)); \
        end(g, target, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL); \
        ++g->stats.video_passes; \
    } while (0)

static YugoView words(YugoView bytes) { return (YugoView){bytes.address, bytes.count / 2}; }

static int32_t copy_plane(BWGpu *g, int i, int width, int height) {
    int pairs = g->pairs && i, bytes = (int)g->color.sample_bytes; Image *to = &g->unpacked[i];
    const VkFormat formats[2][2] = {{VK_FORMAT_R8_UNORM, VK_FORMAT_R8G8_UNORM}, {VK_FORMAT_R16_UNORM, VK_FORMAT_R16G16_UNORM}};
    VkBuffer from = g->import < 0 ? g->uploads[g->upload].buffer : g->imports[g->import].buffer;
    VkDeviceAddress start = g->import < 0 ? g->uploads[g->upload].address : g->imports[g->import].address;
    if ((int64_t)width * height * bytes * (pairs ? 2 : 1) > g->planes[i].count) return fail("Invalid video plane dimensions");
    if (fit_channel(g, to, width, height, formats[bytes == 2][pairs], pairs && i == 2) < 0) return BW_FAILED;
    time_from(g, to, 38 + i, BW_PASS_UNPACK_Y + i, 0);
    change(g, to, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT);
    VkBufferImageCopy area = {.bufferOffset = g->planes[i].address - start, .imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)width, (uint32_t)height, 1}};
    vkCmdCopyBufferToImage(g->frame->commands, from, to->image, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &area);
    change(g, to, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT,
        READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT | VK_ACCESS_2_TRANSFER_READ_BIT);
    time_to(g);
    return 0;
}

static video_Main_DebandParameters deband_plane(const BWGpu *g, int i) {
    video_Main_DebandParameters d = {.width = i ? g->color.chroma_width : g->color.width, .height = i ? g->color.chroma_height : g->color.height, .seed = (uint32_t)i + 1,
        .radius = g->quality.radius, .strength = g->quality.strength, .grain = g->quality.grain,
        .one_round = (uint32_t)g->integrated, .levels = 1, .bias = .5f};
    if (g->unpacked[i].format == VK_FORMAT_R32_SFLOAT) return d;
    d.levels = g->color.sample_bytes == 1 ? 255 : 65535;
    // Hardware decoders have the sample in the upper ten bits, and the others may be anything.
    if (g->color.sample_bytes == 2 && g->color.big_endian == 2) { d.levels = 65535 / 64.f; d.bias = 1 / 128.f; }
    return d;
}
static int32_t encode_source(BWGpu *g) {
    if (!g->has_video) return 0;
    // Hooks and HDR analysis must see unmodified linear light.
    int inverse = g->plan_count && g->plan[0].kind == 4 && !g->plan[0].axis && g->plan[0].width == g->color.width &&
        g->plan[0].height == g->color.height && !g->hooks.count && !g->adaptive;
    if (inverse != g->inverse_sigmoid) { g->inverse_sigmoid = inverse; g->color_dirty = g->video_dirty = 1; }
    if (!g->color_dirty) return 0;
    int cubic = g->quality.cubic && (g->color.subsample_x > 1 || g->color.subsample_y > 1);
    const uint32_t sampled = 1, chroma = cubic ? 3 : 2;
    if (g->import < 0) g->uploads[g->upload].used = g->serial + 1; else g->imports[g->import].used = g->serial + 1;
    if (g->source_dirty && !g->deband) drop_image(g, &g->unpacked[0]);
    for (int i = g->deband ? 0 : 1; i < 3; ++i) {
        if (!g->source_dirty && g->unpacked[i].image && (g->deband || g->unpacked[i].format == VK_FORMAT_R32_SFLOAT)) continue;
        int w = (int)(i ? g->color.chroma_width : g->color.width), h = (int)(i ? g->color.chroma_height : g->color.height);
        if (g->deband && g->copies && g->color.big_endian != 1) {
            if (copy_plane(g, i, w, h) < 0) return BW_FAILED;
            ++g->stats.video_passes; continue;
        }
        if (fit(g, &g->unpacked[i], w, h, VK_FORMAT_R32_SFLOAT) < 0) return BW_FAILED;
        video_Main_video_plane_arguments args = {.plane = g->planes[i], .words = words(g->planes[i]), .p = g->color, .width = (uint32_t)w};
        begin(g, &g->unpacked[i], 38 + i, BW_PASS_UNPACK_Y + i, 0);
        video_Main_video_pair_plane_arguments pair = {.pairs = args.plane, .words = args.words, .p = args.p, .width = args.width, .channel = i == 2};
        if (g->pairs && i) draw_with(g, drawing(g, video_Main_video_pair_plane), &pair, sizeof pair, NULL, 0);
        else draw_with(g, drawing(g, video_Main_video_plane), &args, sizeof args, NULL, 0);
        end(g, &g->unpacked[i], VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
        ++g->stats.video_passes;
    }
    g->source_dirty = 0;
    if (g->deband) for (int i = 1; i < 3; ++i) {
        int w = (int)g->color.chroma_width, h = (int)g->color.chroma_height;
        if (fit(g, &g->debanded[i], w, h, VK_FORMAT_R32_SFLOAT) < 0) return BW_FAILED;
        video_Main_video_deband_plane_arguments args = {.image = VIEW(&g->unpacked[i]), .p = g->color, .sampled = sampled, .d = deband_plane(g, i)};
        PASS(&g->debanded[i], i, i == 1 ? BW_PASS_DEBAND_CB : BW_PASS_DEBAND_CR, 0, video_deband_plane, &args, PIXELS(video_deband_plane, image, &g->unpacked[i]));
    }
    Image *target = &g->linear_light;
    if (fit(g, target, (int)g->color.width, (int)g->color.height, VK_FORMAT_R16G16B16A16_SFLOAT) < 0) return BW_FAILED;
    const Image *cb = g->deband ? &g->debanded[1] : &g->unpacked[1], *cr = g->deband ? &g->debanded[2] : &g->unpacked[2];
    if (g->deband) {
        video_Main_video_color_debanded_arguments args = {.y = VIEW(&g->unpacked[0]), .cb = VIEW(cb), .cr = VIEW(cr), .p = g->color,
            .chroma = chroma, .inverse = (uint32_t)inverse, .d = deband_plane(g, 0)};
        PASS(target, 0, BW_PASS_DEBAND_COLOR, 0, video_color_debanded, &args, PIXELS(video_color_debanded, y, &g->unpacked[0]),
            {video_Main_video_color_debanded_cb_BINDING, cb, cubic}, {video_Main_video_color_debanded_cr_BINDING, cr, cubic});
    } else {
        video_Main_video_color_direct_arguments args = {.y = g->planes[0], .words = words(g->planes[0]), .cb = VIEW(cb), .cr = VIEW(cr), .p = g->color, .width = (uint32_t)g->color.width,
            .chroma = chroma, .inverse = (uint32_t)inverse};
        PASS(target, 3, BW_PASS_COLOR, 0, video_color_direct, &args, {video_Main_video_color_direct_cb_BINDING, cb, cubic}, {video_Main_video_color_direct_cr_BINDING, cr, cubic});
    }
    g->color_dirty = 0;
    return 0;
}

static int32_t stage_compute(BWGpu *g, const Image *input) {
    if (reserve(g, &g->compute_input, (size_t)input->width * (size_t)input->height * 8, LOCAL) < 0) return BW_FAILED;
    // The last kernel may still be reading it.
    wait_memory(g, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, 0);
    change(g, input, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_READ_BIT);
    VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)input->width, (uint32_t)input->height, 1}};
    vkCmdCopyImageToBuffer(g->frame->commands, input->image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, g->compute_input.buffer, 1, &area);
    change(g, input, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, 0, READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT | VK_ACCESS_2_TRANSFER_READ_BIT);
    wait_memory(g, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT);
    return 0;
}
// Yugo takes the grid to be whole workgroups, so their size has to divide the picture's.
static void choose_local(int width, int height, uint32_t local[2]) {
    uint32_t best = 0;
    for (uint32_t y = 1; y <= 8; ++y) for (uint32_t x = 1; x <= 64 && !((uint32_t)height % y); ++x)
        if (!((uint32_t)width % x) && x * y <= 64 && x * y >= best) { best = x * y; local[0] = x; local[1] = y; }
}
static void compute(BWGpu *g, VkPipeline pipeline, const uint32_t local[2], const Image *input, const void *arguments, size_t size, VkPipelineStageFlags2 next, VkAccessFlags2 use) {
    if (!pipeline) { g->broken = 1; return; }
    VkDeviceAddress at = put(g, arguments, size);
    vkCmdBindPipeline(g->frame->commands, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
    vkCmdPushConstants(g->frame->commands, g->computing, VK_SHADER_STAGE_COMPUTE_BIT, 0, sizeof at, &at);
    vkCmdDispatch(g->frame->commands, (uint32_t)input->width / local[0], (uint32_t)input->height / local[1], 1);
    wait_memory(g, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, next, use);
    ++g->stats.passes; ++g->stats.video_passes;
}

static void reset_hdr(BWGpu *g) { g->history_valid = 0; g->reported_peak = 0; ++g->hdr_generation; }
static int32_t encode_hdr(BWGpu *g) {
    if (!g->adaptive || !g->tone.hdr || !g->has_video || !g->hdr_dirty) return 0;
    const Image *input = &g->linear_light;
    int level = 0;
    do {
        if (level == LEVELS) return fail("HDR reduction extent exceeds renderer limit");
        Image *output = &g->levels[level];
        if (fit(g, output, (input->width + 3) / 4, (input->height + 3) / 4, VK_FORMAT_R32G32B32A32_SFLOAT) < 0) return BW_FAILED;
        int slot = (level < 4 ? 49 : 50) + level;
        if (level) {
            video_Main_hdr_reduce_arguments args = {.image = VIEW(input)};
            PASS(output, slot, BW_PASS_HDR_REDUCE, 0, hdr_reduce, &args, PIXELS(hdr_reduce, image, input));
        } else {
            video_Main_hdr_measure_arguments args = {.image = VIEW(input)};
            PASS(output, slot, BW_PASS_HDR_MEASURE, 0, hdr_measure, &args, PIXELS(hdr_measure, image, input));
        }
        input = output; ++level;
    } while (input->width > 1 || input->height > 1);
    for (int i = 0; i < 2; ++i) {
        if (g->histories[i].image) continue;
        if (fit(g, &g->histories[i], 1, 1, VK_FORMAT_R32G32B32A32_SFLOAT) < 0) return BW_FAILED;
        begin(g, &g->histories[i], 53, BW_PASS_HDR_ADAPT, 0); end(g, &g->histories[i], VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
    }
    double delta = g->pts - g->hdr_pts, rate = isfinite(g->speed) && g->speed > 0 ? g->speed : 1;
    int reset = !g->history_valid || !isfinite(delta) || delta <= 0 || delta > 1, next = 1 - g->history;
    const Image *previous = &g->histories[g->history]; Image *output = &g->histories[next];
    video_Main_HdrAdaptParameters p = {.elapsed = reset ? 0 : (float)(delta / rate), .reset = (uint32_t)reset};
    if (g->quality.percentile < 100) {
        const Image *light = &g->linear_light, *bins = &g->bins; uint32_t local[2];
        if (fit(g, &g->bins, (light->width + 3) / 4, (light->height + 1) / 2, VK_FORMAT_R16G16B16A16_UNORM) < 0) return BW_FAILED;
        video_Main_hdr_bins_arguments sorted = {.image = VIEW(light)};
        PASS(bins, 58, BW_PASS_HDR_MEASURE, 0, hdr_bins, &sorted, PIXELS(hdr_bins, image, light));
        if (reserve(g, &g->histogram, HISTOGRAM * 4, LOCAL) < 0) return BW_FAILED;
        wait_memory(g, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, 0);
        vkCmdFillBuffer(g->frame->commands, g->histogram.buffer, 0, HISTOGRAM * 4, 0);
        if (stage_compute(g, bins) < 0) return BW_FAILED;
        choose_local(bins->width, bins->height, local);
        VkPipeline *pipeline = &g->pipelines[video_Main_hdr_histogram];
        if (!*pipeline || memcmp(local, g->histogram_local, sizeof local)) {
            discard(g, (Trash){.pipeline = *pipeline}); memcpy(g->histogram_local, local, sizeof local);
            VkShaderModule module = load(g, video_entries[video_Main_hdr_histogram].symbol);
            *pipeline = module ? make_computing(g, module, video_entries[video_Main_hdr_histogram].symbol, local) : VK_NULL_HANDLE;
            vkDestroyShaderModule(g->device, module, NULL);
        }
        video_Main_hdr_histogram_arguments kernel = {.tiles = {g->compute_input.address, (int64_t)bins->width * bins->height}, .bins = {g->histogram.address, HISTOGRAM}};
        compute(g, *pipeline, local, bins, &kernel, sizeof kernel, VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT);
        video_Main_hdr_percentile_arguments args = {.current = VIEW(input), .previous = VIEW(previous), .p = p,
            .bins = {g->histogram.address, HISTOGRAM / 4}, .rank = (uint32_t)ceil((double)light->width * light->height * g->quality.percentile / 100)};
        PASS(output, 53, BW_PASS_HDR_ADAPT, 0, hdr_percentile, &args, PIXELS(hdr_percentile, current, input), PIXELS(hdr_percentile, previous, previous));
    } else {
        video_Main_hdr_adapt_arguments args = {.current = VIEW(input), .previous = VIEW(previous), .p = p};
        PASS(output, 53, BW_PASS_HDR_ADAPT, 0, hdr_adapt, &args, PIXELS(hdr_adapt, current, input), PIXELS(hdr_adapt, previous, previous));
    }
    Frame *f = g->frame;
    if (reserve(g, &f->peak, 16, READ) < 0) return BW_FAILED;
    change(g, output, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_READ_BIT);
    VkBufferImageCopy pixel = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {1, 1, 1}};
    vkCmdCopyImageToBuffer(f->commands, output->image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, f->peak.buffer, 1, &pixel);
    change(g, output, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, 0, READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT);
    wait_memory(g, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_HOST_BIT, VK_ACCESS_2_HOST_READ_BIT);
    f->measured = 1; f->hdr_generation = g->hdr_generation;
    g->history = next; g->hdr_pts = g->pts; g->history_valid = 1; g->hdr_dirty = 0;
    return 0;
}

static int32_t encode_hooks(BWGpu *g, BWShaderStage stage, const Image **image) {
    const Image *input = *image, *original = input;
    for (int i = 0; g->hooks_enabled && i < g->hooks.count; ++i) {
        Hook *hook = &g->hooks.items[i]; Image *output = &g->hook_images[i];
        if (hook->stage != stage) continue;
        if (fit(g, output, input->width, input->height, VK_FORMAT_R16G16B16A16_SFLOAT) < 0) return BW_FAILED;
        hook_Main_HookParameters p = hook->parameters;
        p.time = (float)fmax(-1e9, fmin(1e9, g->pts)); p.frame = g->picture;
        if (hook->compute) {
            int64_t pixels = (int64_t)input->width * input->height; uint32_t local[2];
            if (reserve(g, &g->compute_output, (size_t)pixels * 8, LOCAL) < 0 || stage_compute(g, input) < 0) return BW_FAILED;
            choose_local(input->width, input->height, local);
            if (!hook->pipeline || memcmp(local, hook->local, sizeof local)) {
                discard(g, (Trash){.pipeline = hook->pipeline}); memcpy(hook->local, local, sizeof local);
                hook->pipeline = make_computing(g, hook->module, "yugo_kernel_Main_hook_kernel", local);
            }
            struct { YugoView image, output; hook_Main_HookParameters p; } args = {{g->compute_input.address, pixels}, {g->compute_output.address, pixels}, p};
            _Static_assert(sizeof args == 64, "shader v2 ABI");
            compute(g, hook->pipeline, local, input, &args, sizeof args, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_READ_BIT);
            change(g, output, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, READERS | VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT);
            VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)input->width, (uint32_t)input->height, 1}};
            vkCmdCopyBufferToImage(g->frame->commands, g->compute_output.buffer, output->image, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &area);
            change(g, output, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT | VK_ACCESS_2_TRANSFER_READ_BIT);
        } else {
            const Image *aux = hook->aux == BW_SOURCE_AUX ? &g->linear_light : original;
            begin(g, output, 41 + i, BW_PASS_HOOK, i);
            if (hook->aux) {
                struct { YugoTexture image, aux; hook_Main_HookParameters p; } args = {VIEW(input), VIEW(aux), p};
                _Static_assert(sizeof args == 64, "shader v2 ABI");
                draw_with(g, hook->pipeline, &args, sizeof args, TEXTURES({0, input, 0}, {1, aux, 0}));
            } else {
                hook_Main_hook_fragment_arguments args = {.image = VIEW(input), .p = p};
                draw_with(g, hook->pipeline, &args, sizeof args, TEXTURES({hook_Main_hook_fragment_image_BINDING, input, 0}));
            }
            end(g, output, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
            ++g->stats.video_passes;
        }
        input = output;
    }
    *image = input;
    return 0;
}

static int32_t encode_video(BWGpu *g) {
    if (!g->has_video || !g->video_dirty) return 0;
    if (!g->planned) return fail("Missing Yugo render plan");
    const Image *input = &g->linear_light; int scaled = 0, used = 0;
    if (encode_hooks(g, BW_PRE_SCALE, &input) < 0) return BW_FAILED;
    for (int i = g->inverse_sigmoid ? 1 : 0; i < g->plan_count; ++i) {
        BWRenderPass p = g->plan[i]; uint32_t sigmoid = 0;
        if (p.kind != 2 && p.kind != 4 && i + 1 < g->plan_count) {
            BWRenderPass next = g->plan[i + 1];
            if (next.kind == 4 && next.width == p.width && next.height == p.height) sigmoid = 1 + (uint32_t)next.axis;
        }
        int from = p.axis ? input->height : input->width, to = p.axis ? p.height : p.width;
        if (p.kind == 5 && (p.width != 2 * input->width || p.height != 2 * input->height)) return fail("EWA 2x pass does not match input dimensions");
        if (p.kind == 6 && ((to != 2 * from && from != 2 * to) || (p.axis ? p.width != input->width : p.height != input->height)))
            return fail("Lanczos3 2x pass does not match input dimensions");
        if (p.kind == 2 && !scaled) { if (encode_hooks(g, BW_POST_SCALE, &input) < 0) return BW_FAILED; scaled = 1; }
        Image *output = &g->steps[used++];
        if (fit(g, output, p.width, p.height, VK_FORMAT_R16G16B16A16_SFLOAT) < 0) return BW_FAILED;
        int slot = 4 + i; YugoTexture image = VIEW(input);
        if (p.kind == 0) {
            video_Main_video_scale_arguments args = {.image = image, .sigmoid = sigmoid};
            PASS(output, slot, BW_PASS_BILINEAR, p.axis, video_scale, &args, TEXTURE(video_scale, image, input));
        } else if (p.kind == 1) {
            video_Main_video_filter_arguments args = {.image = image, .table = {g->weights.address, g->weight_count / 4},
                .p = {.axis = (uint32_t)p.axis, .size = (uint32_t)from, .output_size = (uint32_t)to, .row = (uint32_t)p.row_offset / 4, .taps = (uint32_t)p.taps, .antiring = p.antiring, .sigmoid = sigmoid}};
            PASS(output, slot, BW_PASS_FILTER, p.axis, video_filter, &args, PIXELS(video_filter, image, input));
        } else if (p.kind == 2 && g->adaptive && g->tone.hdr && g->history_valid) {
            const Image *history = &g->histories[g->history];
            video_Main_video_tone_adaptive_arguments args = {.image = image, .history = VIEW(history), .p = g->tone};
            PASS(output, slot, BW_PASS_TONE, p.axis, video_tone_adaptive, &args, PIXELS(video_tone_adaptive, image, input), PIXELS(video_tone_adaptive, history, history));
        } else if (p.kind == 2) {
            video_Main_video_tone_arguments args = {.image = image, .p = g->tone};
            PASS(output, slot, BW_PASS_TONE, p.axis, video_tone, &args, PIXELS(video_tone, image, input));
        } else if (p.kind == 3) {
            video_Main_video_ewa_arguments args = {.image = image, .antiring = p.antiring, .sigmoid = sigmoid};
            PASS(output, slot, BW_PASS_EWA, p.axis, video_ewa, &args, PIXELS(video_ewa, image, input));
        } else if (p.kind == 4) {
            video_Main_video_sigmoid_arguments args = {.image = image, .forward = (uint32_t)p.axis};
            PASS(output, slot, BW_PASS_SIGMOID, p.axis, video_sigmoid, &args, PIXELS(video_sigmoid, image, input));
        } else if (p.kind == 5) {
            video_Main_video_ewa2_arguments args = {.image = image, .antiring = p.antiring, .sigmoid = sigmoid};
            memcpy(&args.taps, g->weights.data, sizeof args.taps);
            PASS(output, slot, BW_PASS_EWA, p.axis, video_ewa2, &args, PIXELS(video_ewa2, image, input));
        } else {
            video_Main_video_filter2_arguments args = {.image = image, .p = {.axis = (uint32_t)p.axis, .size = (uint32_t)from, .output_size = (uint32_t)to, .antiring = p.antiring, .sigmoid = sigmoid}};
            memcpy(&args.weights, g->weights.data + 4 * (size_t)p.row_offset, sizeof args.weights);
            PASS(output, slot, BW_PASS_FILTER, p.axis, video_filter2, &args, PIXELS(video_filter2, image, input));
        }
        input = output;
        if (sigmoid) ++i;
    }
    if (!scaled && encode_hooks(g, BW_POST_SCALE, &input) < 0) return BW_FAILED;
    if (encode_hooks(g, BW_DISPLAY, &input) < 0) return BW_FAILED;
    if (g->has_lut && g->lut_enabled && g->lut_parameters.strength > 0) {
        if (g->lut_data.buffer) {
            change(g, &g->lut, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, READERS, 0, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT);
            VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)g->lut.width, (uint32_t)g->lut.height, 1}};
            vkCmdCopyBufferToImage(g->frame->commands, g->lut_data.buffer, g->lut.image, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &area);
            change(g, &g->lut, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, READERS, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT);
            drop_block(g, &g->lut_data);
        }
        if (fit(g, &g->graded, input->width, input->height, VK_FORMAT_R16G16B16A16_SFLOAT) < 0) return BW_FAILED;
        video_Main_video_lut_arguments args = {.image = VIEW(input), .table = VIEW(&g->lut), .p = g->lut_parameters};
        PASS(&g->graded, 57, BW_PASS_LUT, 0, video_lut, &args, PIXELS(video_lut, image, input), PIXELS(video_lut, table, &g->lut));
        input = &g->graded;
    }
    g->processed = (Image *)input; g->video_dirty = 0;
    return 0;
}

static void draw_shapes(BWGpu *g, const Shapes *shapes, float opacity) {
    if (opacity <= 0) return;
    for (int32_t i = 0; i < shapes->count; ++i) {
        video_Main_osd_corner_arguments corner = {.p = shapes->items[i].p};
        video_Main_osd_color_arguments args = {.p = shapes->items[i].p, .opacity = opacity};
        point_to(g, VK_SHADER_STAGE_VERTEX_BIT, 0, &corner, sizeof corner);
        draw_with(g, drawing(g, video_Main_osd_color), &args, sizeof args, NULL, 0);
    }
}

static void draw_masks(BWGpu *g, const Masks *masks, int kind, float opacity) {
    if (opacity <= 0 || !masks->count) return;
    Frame *f = g->frame;
    if (f->versions[kind] != masks->version) {
        if (reserve(g, &f->masks[kind], masks->size, WRITE) < 0) { g->broken = 1; return; }
        memcpy(f->masks[kind].data, masks->bytes, masks->size); f->versions[kind] = masks->version;
    }
    for (int32_t i = 0; i < masks->count; ++i) {
        const BWOverlayImage *m = &masks->images[i];
        video_Main_OverlayParameters p = {.width = m->width, .height = m->height, .canvas_width = masks->width, .canvas_height = masks->height,
            .x = m->x, .y = m->y, .color = m->color};
        YugoView mask = {f->masks[kind].address + (uint64_t)(m->mask - masks->bytes), (int64_t)m->width * m->height};
        video_Main_subtitle_corner_arguments corner = {.p = p};
        point_to(g, VK_SHADER_STAGE_VERTEX_BIT, 0, &corner, sizeof corner);
        if (kind) {
            video_Main_osd_text_color_arguments args = {.mask = mask, .p = p, .opacity = opacity};
            draw_with(g, drawing(g, video_Main_osd_text_color), &args, sizeof args, NULL, 0);
        } else {
            video_Main_subtitle_color_arguments args = {.mask = mask, .p = p};
            draw_with(g, drawing(g, video_Main_subtitle_color), &args, sizeof args, NULL, 0);
        }
    }
}
static int32_t encode(BWGpu *g, const BWScene *scene, const Image *target, int32_t output, VkImageLayout layout) {
    double started = seconds();
    BWExtent size = scene->size, video = scene->video;
    if (g->has_video && (video.width < 1 || video.height < 1 || video.width > size.width || video.height > size.height)) return fail("Invalid video size");
    if (encode_source(g) < 0 || encode_hdr(g) < 0 || encode_video(g) < 0) return BW_FAILED;
    const Image *image = g->has_video ? g->processed : NULL;
    int full = image && video.width == size.width && video.height == size.height && image->width == size.width && image->height == size.height;
    int controls = (scene->opacity > 0 && (scene->controls->count || scene->labels->count)) || (scene->text_opacity > 0 && (scene->notice->count || scene->text->count));
    if (!full || controls || scene->subtitles->count) {
        if (fit(g, &g->composition, size.width, size.height, VK_FORMAT_R16G16B16A16_SFLOAT) < 0) return BW_FAILED;
        begin(g, &g->composition, 36, BW_PASS_COMPOSITION, 0);
        if (image) {
            viewport(g, (size.width - video.width) / 2, (size.height - video.height) / 2, video.width, video.height);
            if (output == OUTPUT_PQ && g->tone.hdr) {
                video_Main_video_copy_scaled_arguments args = {.image = VIEW(image), .light = HDR_VIDEO / HDR_WHITE};
                draw_with(g, drawing(g, video_Main_video_copy_scaled), &args, sizeof args, TEXTURES(PIXELS(video_copy_scaled, image, image)));
            } else {
                video_Main_video_copy_arguments args = {.image = VIEW(image)};
                draw_with(g, drawing(g, video_Main_video_copy), &args, sizeof args, TEXTURES(PIXELS(video_copy, image, image)));
            }
            draw_masks(g, scene->subtitles, 0, 1);
            viewport(g, 0, 0, size.width, size.height);
        }
        draw_shapes(g, scene->controls, scene->opacity); draw_masks(g, scene->labels, 1, scene->opacity);
        draw_shapes(g, scene->notice, scene->text_opacity); draw_masks(g, scene->text, 2, scene->text_opacity);
        end(g, &g->composition, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
        image = &g->composition;
    } else drop_image(g, &g->composition);
    begin(g, target, 37, output ? BW_PASS_OUTPUT_FLOAT : g->dither == 2 ? BW_PASS_OUTPUT_BLUE : g->dither ? BW_PASS_OUTPUT_ORDERED : BW_PASS_OUTPUT_NONE, 0);
    if (output == OUTPUT_PQ) {
        video_Main_video_output_pq_arguments args = {.image = VIEW(image), .nits = image != &g->composition && g->tone.hdr ? HDR_VIDEO : HDR_WHITE};
        draw_with(g, drawing(g, video_Main_video_output_pq), &args, sizeof args, TEXTURES(PIXELS(video_output_pq, image, image)));
    } else if (output) {
        video_Main_video_output_float_arguments args = {.image = VIEW(image), .edr = output == 2};
        draw_with(g, drawing(g, video_Main_video_output_float), &args, sizeof args, TEXTURES(PIXELS(video_output_float, image, image)));
    } else if (g->dither == 2) {
        video_Main_video_output_blue_arguments args = {.image = VIEW(image), .ranks = {g->blue_noise.address, COUNT(bw_blue_noise)}};
        draw_with(g, drawing(g, video_Main_video_output_blue), &args, sizeof args, TEXTURES(PIXELS(video_output_blue, image, image)));
    } else {
        video_Main_video_output_arguments args = {.image = VIEW(image), .ordered = g->dither == 1};
        draw_with(g, drawing(g, video_Main_video_output), &args, sizeof args, TEXTURES(PIXELS(video_output, image, image)));
    }
    end(g, target, layout);
    timed(&g->stats.encode, started);
    return g->broken ? BW_FAILED : 0;
}

static int32_t start(BWGpu *g, Frame *f, const BWScene *scene) {
    int32_t overlays = scene->subtitles->count + scene->labels->count + scene->text->count + scene->controls->count + scene->notice->count;
    g->frame = f; g->broken = 0; f->argument_end = 0; f->pass_count = 0; f->measured = 0;
    if (reserve(g, &f->arguments, (size_t)(BW_RENDER_PROFILE_SLOTS + 2 * overlays) * ARGUMENT, WRITE) < 0) return BW_FAILED;
    vkResetDescriptorPool(g->device, f->descriptors, 0);
    if (check(vkResetCommandPool(g->device, f->pool, 0), "Starting a frame") < 0) return BW_FAILED;
    VkCommandBufferBeginInfo info = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    if (check(vkBeginCommandBuffer(f->commands, &info), "Starting a frame") < 0) return BW_FAILED;
    if (g->timestamps) { vkCmdResetQueryPool(f->commands, f->queries, 0, QUERIES); mark(g, 0); }
    return 0;
}
static int32_t submit(BWGpu *g, Frame *f, VkSemaphore acquired, VkSemaphore done) {
    mark(g, 1);
    if (check(vkEndCommandBuffer(f->commands), "Recording a frame") < 0) return BW_FAILED;
    VkSemaphoreSubmitInfo wait = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO, .semaphore = acquired, .stageMask = VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT};
    VkSemaphoreSubmitInfo signals[] = {{.sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO, .semaphore = g->timeline, .value = g->serial + 1, .stageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT},
        {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO, .semaphore = done, .stageMask = VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT}};
    VkCommandBufferSubmitInfo commands = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = f->commands};
    VkSubmitInfo2 info = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2, .waitSemaphoreInfoCount = acquired != VK_NULL_HANDLE, .pWaitSemaphoreInfos = &wait,
        .commandBufferInfoCount = 1, .pCommandBufferInfos = &commands, .signalSemaphoreInfoCount = done ? 2 : 1, .pSignalSemaphoreInfos = signals};
    f->submitted = seconds();
    if (check(vkQueueSubmit2(g->queue, 1, &info, VK_NULL_HANDLE), "Sending a frame to the graphics device") < 0) return BW_FAILED;
    f->serial = ++g->serial; f->epoch = g->epoch;
    timed(&g->stats.submit, f->submitted);
    return 0;
}
static int32_t wait_for(BWGpu *g, uint64_t serial) {
    VkSemaphoreWaitInfo info = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_WAIT_INFO, .semaphoreCount = 1, .pSemaphores = &g->timeline, .pValues = &serial};
    double started = seconds();
    VkResult result = vkWaitSemaphores(g->device, &info, 10000000000u);
    timed(&g->stats.wait, started);
    return result == VK_SUCCESS ? 0 : fail("The graphics device stopped responding");
}
static void measure(BWGpu *g, Frame *f) {
    BWStageTiming *latency = &g->stats.completion;
    timed(latency, f->submitted);
    if (g->timestamps) {
        uint64_t times[QUERIES]; uint32_t count = 2 + 2 * (uint32_t)f->pass_count;
        if (vkGetQueryPoolResults(g->device, f->queries, 0, count, sizeof times, times, 8, VK_QUERY_RESULT_64_BIT) == VK_SUCCESS && times[1] >= times[0]) {
            double spent = (double)(times[1] - times[0]) * g->tick;
            ++g->stats.gpu_samples; g->stats.gpu_seconds += spent; g->stats.gpu_max_seconds = fmax(g->stats.gpu_max_seconds, spent);
            for (int i = 0; i < f->pass_count; ++i) {
                BWRenderPassStats *pass = &g->profile[f->pass_slots[i]], *now = &f->passes[i];
                profile_invocation(pass, now->kind, now->axis, now->width, now->height);
                double cost = (double)(times[3 + 2 * i] - times[2 + 2 * i]) * g->tick;
                if (times[3 + 2 * i] < times[2 + 2 * i]) continue;
                ++pass->samples; pass->gpu_seconds += cost; pass->gpu_max_seconds = fmax(pass->gpu_max_seconds, cost); pass->fragment_seconds += cost;
            }
        }
    }
    if (f->measured && f->epoch == g->epoch && f->hdr_generation == g->hdr_generation) {
        float peak; memcpy(&peak, f->peak.data, sizeof peak);
        if (isfinite(peak) && peak >= 1 && peak <= 100) g->reported_peak = peak * 100;
    }
}

static void drop_targets(BWGpu *g) {
    for (uint32_t i = 0; i < g->target_count; ++i) { vkDestroyImageView(g->device, g->targets[i].view, NULL); vkDestroySemaphore(g->device, g->finished[i], NULL); g->targets[i] = (Image){0}; g->finished[i] = VK_NULL_HANDLE; }
    g->target_count = 0;
}
static VkResult make_semaphore(BWGpu *g, VkSemaphore *semaphore) {
    return vkCreateSemaphore(g->device, &(VkSemaphoreCreateInfo){.sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO}, NULL, semaphore);
}
static int32_t rebuild(BWGpu *g, BWExtent size) {
    vkQueueWaitIdle(g->queue);
    drop_targets(g);
    if (g->reserved >= 0) {
        VkSemaphore *acquired = &g->frames[(g->head + g->pending) % g->frame_limit].acquired;
        vkDestroySemaphore(g->device, *acquired, NULL); *acquired = VK_NULL_HANDLE; g->reserved = -1;
        if (check(make_semaphore(g, acquired), "Creating a semaphore") < 0) return BW_FAILED;
    }
    VkSurfaceCapabilitiesKHR able; VkPresentModeKHR modes[16]; uint32_t count = COUNT(modes);
    if (check(vkGetPhysicalDeviceSurfaceCapabilitiesKHR(g->physical, g->surface, &able), "Reading the window's abilities") < 0) return BW_FAILED;
    if (vkGetPhysicalDeviceSurfacePresentModesKHR(g->physical, g->surface, &count, modes) < 0) count = 0;
    // The window waits for the desktop's frame callbacks itself. FIFO would block while it is hidden.
    VkPresentModeKHR mode = VK_PRESENT_MODE_FIFO_KHR;
    for (uint32_t i = 0; i < count; ++i) if (modes[i] == VK_PRESENT_MODE_MAILBOX_KHR) mode = modes[i];
    uint32_t wanted = able.minImageCount > 4 ? able.minImageCount : 4;
    VkSwapchainKHR old = g->swapchain;
    VkSwapchainCreateInfoKHR info = {.sType = VK_STRUCTURE_TYPE_SWAPCHAIN_CREATE_INFO_KHR, .surface = g->surface,
        .minImageCount = able.maxImageCount && wanted > able.maxImageCount ? able.maxImageCount : wanted, .imageFormat = g->quality.output ? HDR_FORMAT : VK_FORMAT_B8G8R8A8_UNORM,
        .imageColorSpace = g->quality.output ? VK_COLOR_SPACE_HDR10_ST2084_EXT : VK_COLOR_SPACE_SRGB_NONLINEAR_KHR, .imageExtent = {(uint32_t)size.width, (uint32_t)size.height}, .imageArrayLayers = 1,
        .imageUsage = VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT, .preTransform = able.currentTransform,
        .compositeAlpha = able.supportedCompositeAlpha & VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR ? VK_COMPOSITE_ALPHA_OPAQUE_BIT_KHR : VK_COMPOSITE_ALPHA_PRE_MULTIPLIED_BIT_KHR,
        .presentMode = mode, .clipped = VK_TRUE, .oldSwapchain = old};
    g->swapchain = VK_NULL_HANDLE; g->target_size = (BWExtent){0, 0};
    VkResult made = vkCreateSwapchainKHR(g->device, &info, NULL, &g->swapchain);
    vkDestroySwapchainKHR(g->device, old, NULL);
    if (check(made, "Preparing the window for drawing") < 0) return BW_FAILED;
    VkImage images[MAX_IMAGES]; uint32_t have = MAX_IMAGES;
    if (vkGetSwapchainImagesKHR(g->device, g->swapchain, &have, images) != VK_SUCCESS) return fail("The window has too many images");
    for (uint32_t i = 0; i < have; ++i) {
        g->targets[i] = (Image){.image = images[i], .format = info.imageFormat, .width = size.width, .height = size.height};
        ++g->target_count;
        if (make_view(g, &g->targets[i]) < 0 || check(make_semaphore(g, &g->finished[i]), "Creating a semaphore") < 0) return BW_FAILED;
    }
    g->described = (VkHdrMetadataEXT){0};
    g->target_size = size; g->outdated = 0; g->rebuilt = seconds();
    return 0;
}

static void describe_light(BWGpu *g) {
    if (!g->set_light) return;
    int hdr = g->has_video && g->tone.hdr;
    float peak = !hdr ? HDR_WHITE : g->light.mastering_max > 0 ? (float)g->light.mastering_max : g->tone.peak;
    VkHdrMetadataEXT now = {.sType = VK_STRUCTURE_TYPE_HDR_METADATA_EXT, .displayPrimaryRed = {.708f, .292f}, .displayPrimaryGreen = {.17f, .797f},
        .displayPrimaryBlue = {.131f, .046f}, .whitePoint = {.3127f, .329f}, .maxLuminance = peak, .minLuminance = hdr ? (float)g->light.mastering_min : 0,
        .maxContentLightLevel = hdr ? (float)g->light.max_cll : HDR_WHITE, .maxFrameAverageLightLevel = hdr ? (float)g->light.max_fall : 0};
    if (now.maxLuminance == g->described.maxLuminance && now.minLuminance == g->described.minLuminance &&
        now.maxContentLightLevel == g->described.maxContentLightLevel && now.maxFrameAverageLightLevel == g->described.maxFrameAverageLightLevel) return;
    g->described = now; g->set_light(g->device, 1, &g->swapchain, &now);
}
static int32_t dead(BWGpu *g) { return fail(g->dead_text); }
static int32_t kill_device(BWGpu *g) { snprintf(g->dead_text, sizeof g->dead_text, "%s", bw_window_error()); g->dead = 1; ++g->stats.failed; return BW_FAILED; }
int32_t bw_gpu_ready(BWGpu *g, BWExtent size) {
    if (g->dead) return dead(g);
    if (g->pending >= g->frame_limit) { ++g->stats.gpu_busy; return 1; }
    if (!g->surface) return 0;
    if (size.width < 1 || size.height < 1 || size.width > MAX_SIZE || size.height > MAX_SIZE) { ++g->stats.surface_skips; return 1; }
    if ((g->outdated || size.width != g->target_size.width || size.height != g->target_size.height) && rebuild(g, size) < 0) return kill_device(g);
    if (g->reserved >= 0) return 0;
    uint32_t index;
    VkResult result = vkAcquireNextImageKHR(g->device, g->swapchain, 0, g->frames[(g->head + g->pending) % g->frame_limit].acquired, VK_NULL_HANDLE, &index);
    if (result == VK_NOT_READY || result == VK_TIMEOUT) { ++g->stats.drawable_misses; return 1; }
    if (result == VK_ERROR_OUT_OF_DATE_KHR) { g->outdated = 1; return 1; }
    if (check(result, "Taking a picture of the window") < 0) return kill_device(g);
    if (result == VK_SUBOPTIMAL_KHR && seconds() - g->rebuilt > 1) g->outdated = 1;
    g->reserved = (int)index;
    if (!g->outdated) return 0;
    if (rebuild(g, size) < 0) return kill_device(g);
    return 1;
}
static void drop_import(BWGpu *g, Import *i) {
    if (!i->picture) return;
    vkDestroyBuffer(g->device, i->buffer, NULL); vkFreeMemory(g->device, i->memory, NULL);
    if (i->held) bw_shared_release(i->picture);
    bw_shared_disown(i->picture);
    *i = (Import){0};
}

static void release_imports(BWGpu *g, uint64_t done) {
    for (int k = 0; k < IMPORTS; ++k) {
        Import *i = &g->imports[k];
        if (!i->picture || k == g->import || i->used > done) continue;
        if (i->held) { i->held = 0; bw_shared_release(i->picture); }
        if (atomic_load(&i->picture->retired)) drop_import(g, i);
    }
}

static int find_import(BWGpu *g, BWSharedPicture *p) {
    const VkExternalMemoryHandleTypeFlagBits kind = VK_EXTERNAL_MEMORY_HANDLE_TYPE_HOST_ALLOCATION_BIT_EXT; int slot = -1;
    for (int k = 0; k < IMPORTS; ++k) { if (g->imports[k].picture == p) return k; if (!g->imports[k].picture) slot = k; }
    VkMemoryHostPointerPropertiesEXT able = {.sType = VK_STRUCTURE_TYPE_MEMORY_HOST_POINTER_PROPERTIES_EXT}; Import made = {.picture = p};
    if (slot < 0 || !g->describe_host || g->describe_host(g->device, kind, p->data, &able) < 0) return -1;
    VkExternalMemoryBufferCreateInfo shared = {.sType = VK_STRUCTURE_TYPE_EXTERNAL_MEMORY_BUFFER_CREATE_INFO, .handleTypes = kind};
    VkBufferCreateInfo info = {.sType = VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .pNext = &shared, .size = p->size,
        .usage = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_SHADER_DEVICE_ADDRESS_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT};
    if (vkCreateBuffer(g->device, &info, NULL, &made.buffer) < 0) return -1;
    VkMemoryRequirements need; vkGetBufferMemoryRequirements(g->device, made.buffer, &need);
    for (uint32_t type = 0; type < g->memory.memoryTypeCount && need.size <= p->size; ++type) {
        if (!(able.memoryTypeBits & need.memoryTypeBits & 1u << type) || !(g->memory.memoryTypes[type].propertyFlags & VK_MEMORY_PROPERTY_HOST_COHERENT_BIT)) continue;
        VkImportMemoryHostPointerInfoEXT from = {.sType = VK_STRUCTURE_TYPE_IMPORT_MEMORY_HOST_POINTER_INFO_EXT, .handleType = kind, .pHostPointer = p->data};
        VkMemoryAllocateFlagsInfo flags = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_FLAGS_INFO, .pNext = &from, .flags = VK_MEMORY_ALLOCATE_DEVICE_ADDRESS_BIT};
        VkMemoryAllocateInfo memory = {.sType = VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, .pNext = &flags, .allocationSize = p->size, .memoryTypeIndex = type};
        if (vkAllocateMemory(g->device, &memory, NULL, &made.memory) < 0) { made.memory = VK_NULL_HANDLE; continue; }
        if (vkBindBufferMemory(g->device, made.buffer, made.memory, 0) < 0) break;
        made.address = vkGetBufferDeviceAddress(g->device, &(VkBufferDeviceAddressInfo){.sType = VK_STRUCTURE_TYPE_BUFFER_DEVICE_ADDRESS_INFO, .buffer = made.buffer});
        bw_shared_own(p); g->imports[slot] = made;
        return slot;
    }
    vkDestroyBuffer(g->device, made.buffer, NULL); vkFreeMemory(g->device, made.memory, NULL);
    return -1;
}
static int32_t take_picture(BWGpu *g, const BWVideoFrame *frame) {
    const video_Main_ColorParameters *p = &frame->color; size_t total = 0, offset[3], bytes[3]; double started = seconds();
    if (p->chroma_width > p->width || p->chroma_height > p->height || !isfinite(frame->display_aspect) || frame->display_aspect <= 0) return fail("Invalid frame dimensions");
    for (int i = 0; i < 3; ++i) {
        bytes[i] = bw_video_plane_size(frame, i);
        if (!bytes[i]) return fail("Invalid video plane dimensions");
        offset[i] = total; total = (total + bytes[i] + 255) & ~(size_t)255;
    }
    BWSharedPicture *shared = frame->surface; uint64_t done = finished(g); int slot = 0, import = -1;
    if (shared) {
        bytes[1] = bytes[2] = 2 * bytes[1]; offset[1] = offset[2] = shared->pairs; total = shared->pairs + bytes[1];
        if (bytes[0] > shared->pairs || total > shared->size) return fail("Decoded picture is too small");
        import = find_import(g, shared);
    }
    if (import >= 0) {
        Import *i = &g->imports[import];
        if (!i->held) { bw_shared_use(shared); i->held = 1; }
        for (int k = 0; k < 3; ++k) g->planes[k] = (YugoView){i->address + offset[k], (int64_t)bytes[k]};
        goto taken;
    }
    while (slot < UPLOADS - 1 && g->uploads[slot].used > done) ++slot;
    if (g->uploads[slot].used > done) return fail("No video memory is free");
    Block *to = &g->uploads[slot];
    if (to->size != total) drop_block(g, to);
    if (reserve(g, to, total, WRITE) < 0) return BW_FAILED;
    if (shared) memcpy(to->data, shared->data, total);
    else for (int i = 0; i < 3; ++i) if (bw_video_copy_plane(to->data + offset[i], bytes[i], frame, i) < 0) return fail("Invalid frame plane or stride");
    for (int i = 0; i < 3; ++i) g->planes[i] = (YugoView){to->address + offset[i], (int64_t)bytes[i]};
    g->upload = slot;
taken:
    if (!g->has_video || g->color.width != p->width || g->color.height != p->height || g->color.transfer != p->transfer) reset_hdr(g);
    g->import = import; g->pairs = shared != NULL;
    release_imports(g, done);
    g->color = *p; g->light = frame->hdr; g->has_video = 1;
    g->source_dirty = g->color_dirty = g->video_dirty = g->hdr_dirty = 1;
    ++g->picture;
    double spent = seconds() - started;
    g->stats.upload_seconds += spent; g->stats.upload_max_seconds = fmax(g->stats.upload_max_seconds, spent); ++g->stats.upload_samples;
    return 0;
}
int32_t bw_gpu_draw(BWGpu *g, const BWVideoFrame *frame, const BWScene *scene, BWPresentation result) {
    int32_t busy = bw_gpu_ready(g, scene->size);
    if (busy) return busy;
    if (frame) {
        if (take_picture(g, frame) < 0) return BW_FAILED;
        g->pts = result.pts; g->speed = result.speed;
    }
    empty_trash(g, finished(g));
    Frame *f = &g->frames[(g->head + g->pending) % g->frame_limit];
    int shown = g->surface != VK_NULL_HANDLE, index = g->reserved;
    const Image *target = shown ? &g->targets[index] : &g->offscreen;
    if (shown && g->quality.output) describe_light(g);
    if (start(g, f, scene) < 0 || encode(g, scene, target, shown && g->quality.output ? OUTPUT_PQ : g->quality.output, shown ? VK_IMAGE_LAYOUT_PRESENT_SRC_KHR : VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL) < 0) return BW_FAILED;
    f->result = result;
    if (submit(g, f, shown ? f->acquired : VK_NULL_HANDLE, shown ? g->finished[index] : VK_NULL_HANDLE) < 0) return kill_device(g);
    if (!shown) {
        if (wait_for(g, f->serial) < 0) return kill_device(g);
        measure(g, f); ++g->stats.completed; ++g->stats.shown;
        return 0;
    }
    g->reserved = -1;
    VkPresentInfoKHR info = {.sType = VK_STRUCTURE_TYPE_PRESENT_INFO_KHR, .waitSemaphoreCount = 1, .pWaitSemaphores = &g->finished[index],
        .swapchainCount = 1, .pSwapchains = &g->swapchain, .pImageIndices = (const uint32_t *)&index};
    VkResult presented = vkQueuePresentKHR(g->queue, &info);
    if (presented == VK_ERROR_OUT_OF_DATE_KHR) g->outdated = 1;
    else if (check(presented, "Showing a picture") < 0) return kill_device(g);
    ++g->pending; g->stats.in_flight = (uint64_t)g->pending; g->stats.in_flight_peak = (uint64_t)fmax((double)g->stats.in_flight_peak, g->pending);
    return 0;
}
BWPresentation bw_gpu_complete(BWGpu *g) {
    if (g->dead) { dead(g); return (BWPresentation){.kind = BW_PRESENT_FAILED}; }
    if (!g->pending) return (BWPresentation){0};
    Frame *f = &g->frames[g->head]; uint64_t value = 0;
    if (check(vkGetSemaphoreCounterValue(g->device, g->timeline, &value), "Waiting for the graphics device") < 0) { kill_device(g); return (BWPresentation){.kind = BW_PRESENT_FAILED}; }
    if (value < f->serial) return (BWPresentation){0};
    measure(g, f);
    BWPresentation result = f->result;
    result.time = seconds(); result.displayed = f->epoch == g->epoch;
    if (result.displayed) ++g->stats.shown; else ++g->stats.stale;
    g->head = (g->head + 1) % g->frame_limit; --g->pending; g->stats.in_flight = (uint64_t)g->pending; ++g->stats.completed;
    return result;
}
int32_t bw_gpu_pending(const BWGpu *g) { return g->pending; }
int32_t bw_gpu_has_video(const BWGpu *g) { return g->has_video; }
void bw_gpu_invalidate(BWGpu *g, int32_t clear_video) {
    ++g->epoch;
    if (!clear_video) return;
    reset_hdr(g); g->has_video = 0; g->processed = NULL; g->picture = 0;
    g->hdr_dirty = g->source_dirty = g->color_dirty = g->video_dirty = 0;
}
int32_t bw_gpu_capture(BWGpu *g, const BWScene *scene, uint8_t *pixels) {
    if (g->dead) return dead(g);
    if (!g->has_video) return fail("Nothing to capture");
    int width = scene->size.width, height = scene->size.height; size_t bytes = (size_t)width * (size_t)height * 4;
    Image target = {0}; Block copy = {0}; Frame *f = &g->frames[CAPTURE]; int profiling = g->profiling; int32_t result = BW_FAILED;
    g->profiling = 0;
    empty_trash(g, finished(g));
    if (fit(g, &target, width, height, VK_FORMAT_B8G8R8A8_UNORM) == 0 && reserve(g, &copy, bytes, READ) == 0 && start(g, f, scene) == 0 &&
        encode(g, scene, &target, 0, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL) == 0) {
        VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)width, (uint32_t)height, 1}};
        vkCmdCopyImageToBuffer(f->commands, target.image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, copy.buffer, 1, &area);
        wait_memory(g, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_HOST_BIT, VK_ACCESS_2_HOST_READ_BIT);
        if (submit(g, f, VK_NULL_HANDLE, VK_NULL_HANDLE) < 0 || wait_for(g, f->serial) < 0) kill_device(g);
        else { memcpy(pixels, copy.data, bytes); result = 0; }
    }
    drop_image(g, &target); drop_block(g, &copy);
    g->profiling = profiling;
    return result;
}

int32_t bw_gpu_quality(BWGpu *g, BWQualityOptions q) {
    if (g->has_video || g->pending || !isfinite(q.strength) || q.strength < 0 || q.strength > 100 || !isfinite(q.grain) || q.grain < 0 || q.grain > 100 ||
        q.radius < 1 || q.radius > 64 || q.cubic < 0 || q.cubic > 1 || q.output < 0 || q.output > 2 || !isfinite(q.percentile) || q.percentile < 1 || q.percentile > 100)
        return fail("Invalid renderer quality settings or rendering already started");
    if (q.output == 1 && g->surface) return fail("16-bit output without --hdr native is not available on Linux");
    if (q.output && g->surface) {
        if (!g->hdr_screen) return fail("This desktop or graphics driver does not accept HDR pictures. Use --hdr auto");
        g->outdated = 1;
    }
    if (!g->surface && fit(g, &g->offscreen, g->offscreen.width, g->offscreen.height, q.output ? VK_FORMAT_R16G16B16A16_SFLOAT : VK_FORMAT_B8G8R8A8_UNORM) < 0) return BW_FAILED;
    g->quality = q;
    return 0;
}
int32_t bw_gpu_dither(BWGpu *g, int32_t mode) {
    if (mode < 0 || mode > 2) return fail("Unknown output dither mode");
    g->dither = mode; return 0;
}
int32_t bw_gpu_deband(BWGpu *g, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail("Invalid deband mode");
    if (g->deband != enabled) { g->deband = enabled; g->color_dirty = g->video_dirty = 1; }
    if (!enabled) for (int i = 0; i < 3; ++i) drop_image(g, &g->debanded[i]);
    return 0;
}
int32_t bw_gpu_hdr_adaptive(BWGpu *g, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail("Invalid adaptive HDR mode");
    if (g->adaptive == enabled) return 0;
    g->adaptive = enabled; reset_hdr(g); g->hdr_dirty = g->video_dirty = 1;
    if (!enabled) { drop_block(g, &g->histogram); drop_image(g, &g->bins); for (int i = 0; i < LEVELS; ++i) drop_image(g, &g->levels[i]); for (int i = 0; i < 2; ++i) drop_image(g, &g->histories[i]); }
    return 0;
}
int32_t bw_gpu_tone(BWGpu *g, const video_Main_ToneParameters *tone, int32_t peak_source) {
    if (!tone || !isfinite(tone->peak) || tone->peak < 100 || tone->peak > 10000 || tone->curve > 3 || tone->hdr > 1 || tone->compress > 1 ||
        peak_source < 0 || peak_source > 4) return fail("Invalid tone mapping parameters");
    if (memcmp(&g->tone, tone, sizeof *tone)) { g->tone = *tone; g->video_dirty = 1; }
    g->peak_source = peak_source;
    return 0;
}
int32_t bw_gpu_plan(BWGpu *g, const BWRenderPass *passes, int32_t count, const float *weights, int32_t weight_count) {
    if (count < 0 || count > PASSES || (count && !passes)) return fail("Invalid render plan");
    if (weight_count < 0 || weight_count > 16777216 || (weight_count && !weights)) return fail("Invalid filter coefficients");
    for (int i = 0; i < count; ++i) {
        const BWRenderPass *p = &passes[i];
        if (p->kind < 0 || p->kind > 6 || p->axis < 0 || p->axis > 1 || p->width < 1 || p->height < 1 || p->width > MAX_SIZE || p->height > MAX_SIZE) return fail("Invalid render pass");
        if (!isfinite(p->antiring) || p->antiring < 0 || p->antiring > 1 || !bw_weights_fit(p, weight_count)) return fail("Invalid filter rows");
    }
    drop_block(g, &g->weights);
    if (weight_count && reserve(g, &g->weights, (size_t)weight_count * 4, WRITE) < 0) { g->planned = 0; return BW_FAILED; }
    if (weight_count) memcpy(g->weights.data, weights, (size_t)weight_count * 4);
    if (count) memcpy(g->plan, passes, (size_t)count * sizeof *passes);
    for (int i = count; i < PASSES; ++i) drop_image(g, &g->steps[i]);
    g->plan_count = count; g->weight_count = weight_count; g->planned = 1; g->video_dirty = 1;
    return 0;
}
int32_t bw_gpu_lut(BWGpu *g, const float *rgba, int32_t size, video_Main_LutParameters p) {
    if (!rgba || size < 2 || size > 65 || p.linear > 1 || !isfinite(p.strength) || p.strength < 0 || p.strength > 1 ||
        !isfinite(p.red_min) || !isfinite(p.green_min) || !isfinite(p.blue_min) || !isfinite(p.red_scale) || !isfinite(p.green_scale) || !isfinite(p.blue_scale) ||
        p.red_scale <= 0 || p.green_scale <= 0 || p.blue_scale <= 0) return fail("Invalid LUT parameters");
    size_t values = (size_t)size * (size_t)size * (size_t)size * 4;
    for (size_t i = 0; i < values; ++i) if (!isfinite(rgba[i]) || fabsf(rgba[i]) > 1e37f) return fail("Invalid LUT table value");
    drop_image(g, &g->lut); drop_block(g, &g->lut_data); g->has_lut = 0;
    if (fit(g, &g->lut, size, size * size, VK_FORMAT_R32G32B32A32_SFLOAT) < 0 || reserve(g, &g->lut_data, values * 4, WRITE) < 0) return BW_FAILED;
    memcpy(g->lut_data.data, rgba, values * 4);
    g->has_lut = g->lut_enabled = 1; g->lut_parameters = p; g->video_dirty = 1;
    return 0;
}
int32_t bw_gpu_lut_settings(BWGpu *g, int32_t enabled, float strength) {
    if (!g->has_lut || (enabled != 0 && enabled != 1) || !isfinite(strength) || strength < 0 || strength > 1) return fail("Invalid LUT setting");
    if (g->lut_enabled != enabled || g->lut_parameters.strength != strength) { g->lut_enabled = enabled; g->lut_parameters.strength = strength; g->video_dirty = 1; }
    return 0;
}

static int32_t load_hook(BWGpu *g, Hook *hook, const char *path, hook_Main_HookParameters p) {
    BWShaderPackage package;
    if (bw_read_shader(path, &package) < 0) return BW_FAILED;
    *hook = (Hook){.stage = package.stage, .aux = package.aux, .compute = package.compute, .parameters = p, .path = strdup(path)};
    VkShaderModuleCreateInfo info = {.sType = VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = package.bytes, .pCode = package.code};
    int32_t result = hook->path ? check(vkCreateShaderModule(g->device, &info, NULL, &hook->module), "Loading a shader") : BW_FAILED;
    free(package.code);
    if (!result && !hook->compute) {
        hook->pipeline = make_drawing(g, (const VkShaderModule[]){hook->module, hook->module}, "yugo_vertex_Main_hook_corner",
            hook->aux ? "yugo_fragment_Main_hook_aux_fragment" : "yugo_fragment_Main_hook_fragment", VK_FORMAT_R16G16B16A16_SFLOAT, 0);
        if (!hook->pipeline) result = BW_FAILED;
    }
    return result;
}
static void drop_hooks(BWGpu *g, Hooks *hooks) {
    for (int i = 0; i < hooks->count; ++i) { discard(g, (Trash){.pipeline = hooks->items[i].pipeline, .module = hooks->items[i].module}); free(hooks->items[i].path); }
    *hooks = (Hooks){0};
}
int32_t bw_gpu_shader(BWGpu *g, const char *path, float p0, float p1, float p2, float p3) {
    if (g->loading || g->pending || g->has_video || g->hooks.count >= BW_MAX_SHADER_HOOKS || !path || !isfinite(p0) || !isfinite(p1) || !isfinite(p2) || !isfinite(p3))
        return fail("Shader hooks must be configured before playback (maximum eight)");
    Hook *hook = &g->hooks.items[g->hooks.count++];
    if (load_hook(g, hook, path, (hook_Main_HookParameters){.p0 = p0, .p1 = p1, .p2 = p2, .p3 = p3}) == 0) return 0;
    discard(g, (Trash){.pipeline = hook->pipeline, .module = hook->module}); free(hook->path);
    *hook = (Hook){0}; --g->hooks.count;
    return BW_FAILED;
}
int32_t bw_gpu_shader_toggle(BWGpu *g) {
    if (!g->hooks.count) return 0;
    g->hooks_enabled = !g->hooks_enabled; g->video_dirty = 1;
    return g->hooks_enabled ? 1 : 2;
}

static void *load_hooks(void *data) {
    BWGpu *g = data;
    for (int i = 0; i < g->hooks.count && !g->load_failed; ++i) {
        const Hook *old = &g->hooks.items[i]; ++g->replacement.count;
        if (load_hook(g, &g->replacement.items[i], old->path, old->parameters) < 0) {
            g->load_failed = 1; snprintf(g->load_error, sizeof g->load_error, "Shader reload failed (%s): %s", old->path, bw_window_error());
        }
    }
    atomic_store(&g->loaded, 1);
    return NULL;
}
int32_t bw_gpu_shader_reload(BWGpu *g) {
    if (!g->hooks.count) return 0;
    if (g->loading) return 2;
    g->load_failed = 0; atomic_store(&g->loaded, 0);
    if (pthread_create(&g->loader, NULL, load_hooks, g)) return fail("Could not start loading the shaders");
    g->loading = 1;
    return 1;
}
int32_t bw_gpu_shader_poll(BWGpu *g) {
    if (!g->loading || !atomic_load(&g->loaded)) return 0;
    pthread_join(g->loader, NULL); g->loading = 0;
    if (g->load_failed) { drop_hooks(g, &g->replacement); return fail(g->load_error); }
    drop_hooks(g, &g->hooks); g->hooks = g->replacement; g->replacement = (Hooks){0}; g->video_dirty = 1;
    return 1;
}

int32_t bw_gpu_frame_limit(BWGpu *g, int32_t frames) {
    if (frames < 1 || frames > FRAMES || g->pending || g->reserved >= 0) return fail("GPU frame limit requires 1 or 2 and no pending commands");
    g->frame_limit = frames; g->head = 0; return 0;
}
int32_t bw_gpu_profile(BWGpu *g, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail("Invalid profiling mode");
    if (g->pending) return fail("Cannot change profiling with commands outstanding");
    g->profiling = enabled; memset(g->profile, 0, sizeof g->profile);
    return enabled && g->timestamps;
}
const char *bw_gpu_profile_reason(const BWGpu *g) { return !g->profiling ? "disabled" : g->timestamps ? "available" : "this device has no timestamps"; }
BWRenderPassStats bw_gpu_pass_stats(const BWGpu *g, int32_t slot) { return slot < 0 || slot >= BW_RENDER_PROFILE_SLOTS ? (BWRenderPassStats){0} : g->profile[slot]; }
BWRenderStats bw_gpu_stats(const BWGpu *g) {
    BWRenderStats result = g->stats;
    result.frame_limit = (uint64_t)g->frame_limit; result.hdr = (int32_t)g->tone.hdr;
    result.source_peak = g->tone.hdr ? g->tone.peak : 0; result.peak_source = g->peak_source;
    if (g->adaptive && g->tone.hdr && g->reported_peak > 0) { result.source_peak = g->reported_peak; result.peak_source = 5; }
    result.intermediate_bytes = g->image_bytes + g->histogram.bytes + g->compute_input.bytes + g->compute_output.bytes + g->weights.bytes;
    result.resource_bytes = g->image_bytes + g->block_bytes;
    return result;
}
void bw_gpu_reset_stats(BWGpu *g) { if (!g->pending) { g->stats = (BWRenderStats){0}; memset(g->profile, 0, sizeof g->profile); } }
const char *bw_gpu_name(const BWGpu *g) { return g->name; }

#define FEATURES \
    VkPhysicalDeviceVulkan13Features v13 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES}; \
    VkPhysicalDeviceVulkan12Features v12 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES, .pNext = &v13}; \
    VkPhysicalDeviceVulkan11Features v11 = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_FEATURES, .pNext = &v12}; \
    VkPhysicalDeviceFeatures2 features = {.sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &v11}
#define NEEDED(use) use(features.features.shaderInt64) use(features.features.shaderInt16) use(v11.storageBuffer16BitAccess) use(v12.storageBuffer8BitAccess) \
    use(v12.shaderFloat16) use(v12.shaderInt8) use(v12.bufferDeviceAddress) use(v12.timelineSemaphore) use(v13.synchronization2) use(v13.dynamicRendering) \
    use(v13.shaderDemoteToHelperInvocation) use(v13.maintenance4)
static int suitable(BWGpu *g, VkPhysicalDevice device) {
    VkPhysicalDeviceProperties about; vkGetPhysicalDeviceProperties(device, &about);
    if (about.apiVersion < VK_API_VERSION_1_3) return 0;
    FEATURES;
    vkGetPhysicalDeviceFeatures2(device, &features);
    int able = 1;
#define USE(feature) able = able && feature;
    NEEDED(USE)
#undef USE
    VkFormatProperties r32f; vkGetPhysicalDeviceFormatProperties(device, VK_FORMAT_R32_SFLOAT, &r32f);
    if (!able || !(r32f.optimalTilingFeatures & VK_FORMAT_FEATURE_SAMPLED_IMAGE_FILTER_LINEAR_BIT)) return 0;
    g->copies = 1;
    for (int i = 0; i < 4; ++i) {
        const VkFormat formats[] = {VK_FORMAT_R8_UNORM, VK_FORMAT_R8G8_UNORM, VK_FORMAT_R16_UNORM, VK_FORMAT_R16G16_UNORM};
        const VkFormatFeatureFlags uses = VK_FORMAT_FEATURE_SAMPLED_IMAGE_BIT | VK_FORMAT_FEATURE_COLOR_ATTACHMENT_BIT | VK_FORMAT_FEATURE_TRANSFER_SRC_BIT | VK_FORMAT_FEATURE_TRANSFER_DST_BIT;
        VkFormatProperties able; vkGetPhysicalDeviceFormatProperties(device, formats[i], &able);
        if ((able.optimalTilingFeatures & uses) != uses) g->copies = 0;
    }
    VkQueueFamilyProperties families[32]; uint32_t count = COUNT(families);
    vkGetPhysicalDeviceQueueFamilyProperties(device, &count, families);
    for (uint32_t i = 0; i < count; ++i) {
        const VkQueueFlags both = VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_COMPUTE_BIT; VkBool32 shows = VK_TRUE;
        if ((families[i].queueFlags & both) != both) continue;
        if (g->surface) {
            VkSurfaceFormatKHR formats[256]; uint32_t kinds = COUNT(formats); int found = 0;
            if (vkGetPhysicalDeviceSurfaceSupportKHR(device, i, g->surface, &shows) < 0 || !shows ||
                vkGetPhysicalDeviceSurfaceFormatsKHR(device, g->surface, &kinds, formats) < 0) continue;
            g->hdr_screen = 0;
            for (uint32_t k = 0; k < kinds; ++k) {
                found |= formats[k].format == VK_FORMAT_B8G8R8A8_UNORM && formats[k].colorSpace == VK_COLOR_SPACE_SRGB_NONLINEAR_KHR;
                g->hdr_screen |= formats[k].format == HDR_FORMAT && formats[k].colorSpace == VK_COLOR_SPACE_HDR10_ST2084_EXT;
            }
            if (!found) continue;
        }
        g->family = i; g->timestamps = families[i].timestampValidBits == 64 || families[i].timestampValidBits >= 36; g->tick = about.limits.timestampPeriod * 1e-9;
        snprintf(g->name, sizeof g->name, "%s", about.deviceName); g->integrated = about.deviceType == VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU;
        return about.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU ? 1 : 2;
    }
    return 0;
}
static int32_t choose_device(BWGpu *g, const char *name) {
    VkPhysicalDevice devices[16]; uint32_t count = COUNT(devices);
    if (vkEnumeratePhysicalDevices(g->instance, &count, devices) < 0) count = 0;
    for (uint32_t i = 0; i < count; ++i) {
        VkPhysicalDeviceProperties about; vkGetPhysicalDeviceProperties(devices[i], &about);
        if (name && !strcasestr(about.deviceName, name)) continue;
        if (suitable(g, devices[i]) >= (name ? 1 : 2)) { g->physical = devices[i]; return 0; }
    }
    return fail(name ? "No suitable Vulkan 1.3 device has this name" : "No suitable Vulkan 1.3 device");
}
static int32_t make_device(BWGpu *g) {
    FEATURES;
#define USE(feature) feature = VK_TRUE;
    NEEDED(USE)
#undef USE
    const float priority = 1; const char *extensions[3]; uint32_t extension_count = 0;
    int describes = 0, shares = 0;
    {
        uint32_t count = 0; vkEnumerateDeviceExtensionProperties(g->physical, NULL, &count, NULL);
        VkExtensionProperties *all = calloc(count + 1, sizeof *all);
        if (all && vkEnumerateDeviceExtensionProperties(g->physical, NULL, &count, all) >= 0)
            for (uint32_t i = 0; i < count; ++i) {
                describes |= g->hdr_screen && !strcmp(all[i].extensionName, VK_EXT_HDR_METADATA_EXTENSION_NAME);
                shares |= !strcmp(all[i].extensionName, VK_EXT_EXTERNAL_MEMORY_HOST_EXTENSION_NAME);
            }
        free(all);
    }
    if (g->surface) extensions[extension_count++] = VK_KHR_SWAPCHAIN_EXTENSION_NAME;
    if (g->surface && describes) extensions[extension_count++] = VK_EXT_HDR_METADATA_EXTENSION_NAME;
    if (shares) extensions[extension_count++] = VK_EXT_EXTERNAL_MEMORY_HOST_EXTENSION_NAME;
    VkDeviceQueueCreateInfo queue = {.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = g->family, .queueCount = 1, .pQueuePriorities = &priority};
    VkDeviceCreateInfo info = {.sType = VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &features, .queueCreateInfoCount = 1, .pQueueCreateInfos = &queue,
        .enabledExtensionCount = extension_count, .ppEnabledExtensionNames = extensions};
    if (check(vkCreateDevice(g->physical, &info, NULL, &g->device), "Opening the graphics device") < 0) return BW_FAILED;
    if (shares) g->describe_host = (PFN_vkGetMemoryHostPointerPropertiesEXT)vkGetDeviceProcAddr(g->device, "vkGetMemoryHostPointerPropertiesEXT");
    if (describes) g->set_light = (PFN_vkSetHdrMetadataEXT)vkGetDeviceProcAddr(g->device, "vkSetHdrMetadataEXT");
    vkGetDeviceQueue(g->device, g->family, 0, &g->queue);
    vkGetPhysicalDeviceMemoryProperties(g->physical, &g->memory);
    VkSemaphoreTypeCreateInfo type = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_TYPE_CREATE_INFO, .semaphoreType = VK_SEMAPHORE_TYPE_TIMELINE};
    VkSemaphoreCreateInfo timeline = {.sType = VK_STRUCTURE_TYPE_SEMAPHORE_CREATE_INFO, .pNext = &type};
    VkSamplerCreateInfo sampler = {.sType = VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO, .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE,
        .addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .addressModeW = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE};
    VkSamplerCreateInfo smooth = sampler; smooth.magFilter = smooth.minFilter = VK_FILTER_LINEAR;
    VkDescriptorSetLayoutBinding bindings[8];
    for (uint32_t i = 0; i < 8; ++i) bindings[i] = (VkDescriptorSetLayoutBinding){.binding = i, .descriptorType = VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, .descriptorCount = 1, .stageFlags = VK_SHADER_STAGE_FRAGMENT_BIT};
    VkDescriptorSetLayoutCreateInfo set = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = 8, .pBindings = bindings};
    if (check(vkCreateSemaphore(g->device, &timeline, NULL, &g->timeline), "Creating a semaphore") < 0 ||
        check(vkCreateSampler(g->device, &sampler, NULL, &g->nearest), "Creating a sampler") < 0 || check(vkCreateSampler(g->device, &smooth, NULL, &g->linear), "Creating a sampler") < 0 ||
        check(vkCreateDescriptorSetLayout(g->device, &set, NULL, &g->set), "Creating a layout") < 0) return BW_FAILED;
    const VkPushConstantRange places[] = {{VK_SHADER_STAGE_VERTEX_BIT, 0, 8}, {VK_SHADER_STAGE_FRAGMENT_BIT, 8, 8}, {VK_SHADER_STAGE_COMPUTE_BIT, 0, 8}};
    VkPipelineLayoutCreateInfo layout = {.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &g->set, .pushConstantRangeCount = 2, .pPushConstantRanges = places};
    VkPipelineLayoutCreateInfo kernels = {.sType = VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .pushConstantRangeCount = 1, .pPushConstantRanges = places + 2};
    if (check(vkCreatePipelineLayout(g->device, &layout, NULL, &g->drawing), "Creating a layout") < 0 || check(vkCreatePipelineLayout(g->device, &kernels, NULL, &g->computing), "Creating a layout") < 0) return BW_FAILED;
    for (int i = 0; i < COUNT(g->frames); ++i) {
        Frame *f = &g->frames[i];
        VkCommandPoolCreateInfo pool = {.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = g->family};
        if (check(vkCreateCommandPool(g->device, &pool, NULL, &f->pool), "Creating a command pool") < 0) return BW_FAILED;
        VkCommandBufferAllocateInfo buffer = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = f->pool, .commandBufferCount = 1};
        VkDescriptorPoolSize amount = {VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, 8 * 2 * BW_RENDER_PROFILE_SLOTS};
        VkDescriptorPoolCreateInfo descriptors = {.sType = VK_STRUCTURE_TYPE_DESCRIPTOR_POOL_CREATE_INFO, .maxSets = 2 * BW_RENDER_PROFILE_SLOTS, .poolSizeCount = 1, .pPoolSizes = &amount};
        VkQueryPoolCreateInfo queries = {.sType = VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = QUERIES};
        if (check(vkAllocateCommandBuffers(g->device, &buffer, &f->commands), "Creating commands") < 0 || check(vkCreateDescriptorPool(g->device, &descriptors, NULL, &f->descriptors), "Creating descriptors") < 0 ||
            (g->timestamps && check(vkCreateQueryPool(g->device, &queries, NULL, &f->queries), "Creating queries") < 0) || check(make_semaphore(g, &f->acquired), "Creating a semaphore") < 0) return BW_FAILED;
    }
    if (reserve(g, &g->blue_noise, sizeof bw_blue_noise, WRITE) < 0) return BW_FAILED;
    memcpy(g->blue_noise.data, bw_blue_noise, sizeof bw_blue_noise);
    return 0;
}
BWGpu *bw_gpu_open(struct wl_display *display, struct wl_surface *surface, const char *name, int32_t width, int32_t height) {
    BWGpu *g = calloc(1, sizeof *g);
    if (!g) { fail("Renderer allocation failed"); return NULL; }
    pthread_mutex_init(&g->lock, NULL); pthread_cond_init(&g->made, NULL);
    g->import = -1; g->reserved = -1; g->frame_limit = FRAMES; g->dither = 1; g->hooks_enabled = 1; g->speed = 1; g->tone.peak = 1000;
    g->quality = (BWQualityOptions){.strength = 3, .radius = 16, .percentile = 100};
    const BWVulkan *vulkan = bw_vulkan();
    if (vulkan->result == VK_ERROR_INCOMPATIBLE_DRIVER) { fail("Vulkan 1.3 is not installed"); goto failed; }
    if (check(vulkan->result, "Starting Vulkan") < 0) goto failed;
    if (display && !vulkan->windows) { fail("Vulkan cannot draw in Wayland windows"); goto failed; }
    g->instance = vulkan->instance;
    if (display) {
        VkWaylandSurfaceCreateInfoKHR window = {.sType = VK_STRUCTURE_TYPE_WAYLAND_SURFACE_CREATE_INFO_KHR, .display = display, .surface = surface};
        if (check(vkCreateWaylandSurfaceKHR(g->instance, &window, NULL, &g->surface), "Drawing in the window") < 0) goto failed;
    }
    if (choose_device(g, name) < 0 || make_device(g) < 0) goto failed;
    while (display && g->helper_count < HELPERS && !pthread_create(&g->helpers[g->helper_count], NULL, prepare_ahead, g)) ++g->helper_count;
    if (!display && fit(g, &g->offscreen, width, height, VK_FORMAT_B8G8R8A8_UNORM) < 0) goto failed;
    return g;
failed:
    bw_gpu_close(g);
    return NULL;
}
int32_t bw_gpu_find_faster(const BWGpu *g, char name[256]) {
    if (!g->timestamps || !g->integrated) return 0;
    VkPhysicalDevice devices[16]; uint32_t count = COUNT(devices);
    if (vkEnumeratePhysicalDevices(g->instance, &count, devices) < 0) return 0;
    for (uint32_t i = 0; i < count; ++i) {
        VkPhysicalDeviceProperties about; vkGetPhysicalDeviceProperties(devices[i], &about);
        if (about.deviceType != VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU || about.apiVersion < VK_API_VERSION_1_3) continue;
        snprintf(name, 256, "%s", about.deviceName);
        return 1;
    }
    return 0;
}
void bw_gpu_prepare(BWGpu *g) {
    for (int i = 0; i < g->helper_count; ++i) pthread_join(g->helpers[i], NULL);
    g->helper_count = 0;
}
int32_t bw_gpu_adopt(BWGpu *g, const BWGpu *from, const float *lut) {
    if (g->pending || from->pending || from->loading || g->has_video) return fail("The graphics devices are busy");
    if (bw_gpu_quality(g, from->quality) < 0 || bw_gpu_deband(g, from->deband) < 0 || bw_gpu_hdr_adaptive(g, from->adaptive) < 0) return BW_FAILED;
    if (from->planned && bw_gpu_plan(g, from->plan, from->plan_count, (const float *)(const void *)from->weights.data, from->weight_count) < 0) return BW_FAILED;
    if (from->has_lut) {
        if (bw_gpu_lut(g, lut, from->lut.width, from->lut_parameters) < 0) return BW_FAILED;
        g->lut_enabled = from->lut_enabled;
    }
    for (int i = 0; i < from->hooks.count; ++i) {
        const Hook *h = &from->hooks.items[i];
        if (bw_gpu_shader(g, h->path, h->parameters.p0, h->parameters.p1, h->parameters.p2, h->parameters.p3) < 0) return BW_FAILED;
    }
    g->hooks_enabled = from->hooks_enabled; g->dither = from->dither; g->tone = from->tone; g->peak_source = from->peak_source;
    g->frame_limit = from->frame_limit; g->speed = from->speed; g->picture = from->picture; g->epoch = from->epoch;
    g->stats = from->stats; g->profiling = from->profiling; memcpy(g->profile, from->profile, sizeof g->profile);
    return 0;
}
void bw_gpu_close(BWGpu *g) {
    if (!g) return;
    if (g->loading) pthread_join(g->loader, NULL);
    pthread_mutex_lock(&g->lock); g->closing = 1; pthread_mutex_unlock(&g->lock);
    for (int i = 0; i < g->helper_count; ++i) pthread_join(g->helpers[i], NULL);
    if (g->device) {
        vkDeviceWaitIdle(g->device);
        drop_hooks(g, &g->hooks); drop_hooks(g, &g->replacement);
        empty_trash(g, UINT64_MAX);
        Image *images[] = {&g->offscreen, &g->linear_light, &g->composition, &g->graded, &g->lut, &g->histories[0], &g->histories[1]};
        Block *blocks[] = {&g->weights, &g->blue_noise, &g->histogram, &g->compute_input, &g->compute_output, &g->lut_data};
        for (int i = 0; i < COUNT(images); ++i) destroy_image(g, images[i]);
        for (int i = 0; i < COUNT(blocks); ++i) destroy_block(g, blocks[i]);
        for (int i = 0; i < 3; ++i) { destroy_image(g, &g->unpacked[i]); destroy_image(g, &g->debanded[i]); }
        for (int i = 0; i < PASSES; ++i) destroy_image(g, &g->steps[i]);
        for (int i = 0; i < LEVELS; ++i) destroy_image(g, &g->levels[i]);
        destroy_image(g, &g->bins);
        for (int i = 0; i < BW_MAX_SHADER_HOOKS; ++i) destroy_image(g, &g->hook_images[i]);
        for (int i = 0; i < UPLOADS; ++i) destroy_block(g, &g->uploads[i]);
        for (int i = 0; i < IMPORTS; ++i) drop_import(g, &g->imports[i]);
        drop_targets(g);
        if (g->swapchain) vkDestroySwapchainKHR(g->device, g->swapchain, NULL);
        for (int i = 0; i < COUNT(g->frames); ++i) {
            Frame *f = &g->frames[i];
            destroy_block(g, &f->arguments); destroy_block(g, &f->peak);
            for (int k = 0; k < 3; ++k) destroy_block(g, &f->masks[k]);
            vkDestroyCommandPool(g->device, f->pool, NULL); vkDestroyDescriptorPool(g->device, f->descriptors, NULL);
            vkDestroyQueryPool(g->device, f->queries, NULL); vkDestroySemaphore(g->device, f->acquired, NULL);
        }
        for (int i = 0; i < video_entry_count; ++i) vkDestroyPipeline(g->device, g->pipelines[i], NULL);
        vkDestroySemaphore(g->device, g->timeline, NULL);
        vkDestroyPipelineLayout(g->device, g->drawing, NULL); vkDestroyPipelineLayout(g->device, g->computing, NULL);
        vkDestroyDescriptorSetLayout(g->device, g->set, NULL); vkDestroySampler(g->device, g->linear, NULL); vkDestroySampler(g->device, g->nearest, NULL);
        vkDestroyDevice(g->device, NULL);
    }
    if (g->surface) vkDestroySurfaceKHR(g->instance, g->surface, NULL);
    pthread_mutex_destroy(&g->lock); pthread_cond_destroy(&g->made);
    free(g->trash); free(g);
}
