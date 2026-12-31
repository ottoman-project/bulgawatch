#include "hardware_copy.h"
#include "picture_slots.h"
#include "vulkan_instance.h"
#include <libavutil/hwcontext.h>
#include <libavutil/hwcontext_vulkan.h>
#include <libavutil/log.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

#define FUNCTIONS(use) use(CreateCommandPool) use(DestroyCommandPool) use(ResetCommandPool) use(AllocateCommandBuffers) use(BeginCommandBuffer) \
    use(EndCommandBuffer) use(CreateFence) use(DestroyFence) use(ResetFences) use(WaitForFences) use(CmdPipelineBarrier2) use(QueueSubmit2)
typedef struct Functions { FUNCTIONS(BW_VULKAN_FIELD) } Functions;

static void *keep_device(void *device) { return av_buffer_ref(device); }
static void drop_device(void *device) { AVBufferRef *ref = device; av_buffer_unref(&ref); }
static void release(void *slot, uint8_t *data) { (void)data; bw_shared_release(slot); }
static AVBufferRef *use_picture(BWSharedPicture *p) {
    AVBufferRef *user = av_buffer_create(p->data, p->size, release, p, AV_BUFFER_FLAG_READONLY);
    if (user) bw_shared_use(p);
    return user;
}

struct BWCopier {
    AVBufferRef *device; AVBufferRef *source, *mapped;
    AVVulkanDeviceContext *vulkan; Functions vk; BWSlots slots;
    VkQueue queue; uint32_t family; VkCommandPool pool; VkCommandBuffer commands; VkFence fence;
};

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static AVBufferRef *partner, *partner_of;

static void leave(BWCopier *c) {
    bw_slots_close(&c->slots);
    if (c->device) {
        if (c->fence) c->vk.DestroyFence(c->vulkan->act_dev, c->fence, NULL);
        if (c->pool) c->vk.DestroyCommandPool(c->vulkan->act_dev, c->pool, NULL);
    }
    c->fence = VK_NULL_HANDLE; c->pool = VK_NULL_HANDLE;
    av_buffer_unref(&c->source); av_buffer_unref(&c->mapped); av_buffer_unref(&c->device);
}
BWCopier *bw_copier_open(void) { return calloc(1, sizeof(BWCopier)); }
void bw_copier_close(BWCopier *c) { if (c) { leave(c); free(c); } }

static int enter(BWCopier *c, AVBufferRef *device) {
    if (c->device && c->device->data == device->data) return 1;
    leave(c);
    AVVulkanDeviceContext *v = ((AVHWDeviceContext *)device->data)->hwctx; int able = 0;
    for (int i = 0; i < v->nb_enabled_dev_extensions; ++i) able |= !strcmp(v->enabled_dev_extensions[i], VK_EXT_EXTERNAL_MEMORY_HOST_EXTENSION_NAME);
    int chosen = -1;
    for (int i = 0; i < v->nb_qf; ++i) {
        const VkQueueFlags other = VK_QUEUE_GRAPHICS_BIT | VK_QUEUE_COMPUTE_BIT, video = VK_QUEUE_VIDEO_DECODE_BIT_KHR | VK_QUEUE_VIDEO_ENCODE_BIT_KHR;
        if (v->qf[i].num < 1 || (v->qf[i].flags & video) || !(v->qf[i].flags & (other | VK_QUEUE_TRANSFER_BIT))) continue;
        if (chosen < 0 || !(v->qf[i].flags & other)) chosen = i;
    }
    if (!able || chosen < 0) return 0;
    PFN_vkGetDeviceProcAddr find = (PFN_vkGetDeviceProcAddr)v->get_proc_addr(v->inst, "vkGetDeviceProcAddr");
    PFN_vkGetPhysicalDeviceMemoryProperties describe = (PFN_vkGetPhysicalDeviceMemoryProperties)v->get_proc_addr(v->inst, "vkGetPhysicalDeviceMemoryProperties");
    PFN_vkGetDeviceQueue2 take = find ? (PFN_vkGetDeviceQueue2)find(v->act_dev, "vkGetDeviceQueue2") : NULL;
    if (!describe || !take) return 0;
#define FIND(name) c->vk.name = (PFN_vk##name)find(v->act_dev, "vk" #name); if (!c->vk.name) return 0;
    FUNCTIONS(FIND)
    VkPhysicalDeviceMemoryProperties memory; describe(v->phys_dev, &memory);
    c->device = av_buffer_ref(device); c->vulkan = v; c->family = (uint32_t)v->qf[chosen].idx;
    if (!c->device || !bw_slots_open(&c->slots, v->act_dev, find, &memory, (BWDeviceOwner){device, keep_device, drop_device})) return 0;
    VkDeviceQueueInfo2 queue = {.sType = VK_STRUCTURE_TYPE_DEVICE_QUEUE_INFO_2, .queueFamilyIndex = c->family};
#if LIBAVUTIL_VERSION_MAJOR >= 61
    queue.flags = v->queue_flags;
#endif
    take(v->act_dev, &queue, &c->queue);
    VkCommandPoolCreateInfo pool = {.sType = VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = c->family};
    VkFenceCreateInfo fence = {.sType = VK_STRUCTURE_TYPE_FENCE_CREATE_INFO};
    if (!c->queue || c->vk.CreateCommandPool(v->act_dev, &pool, NULL, &c->pool) < 0 || c->vk.CreateFence(v->act_dev, &fence, NULL, &c->fence) < 0) return 0;
    VkCommandBufferAllocateInfo commands = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = c->pool, .commandBufferCount = 1};
    return c->vk.AllocateCommandBuffers(v->act_dev, &commands, &c->commands) >= 0;
}

static AVFrame *map(BWCopier *c, const AVFrame *frame) {
    if (!c->source || c->source->data != frame->hw_frames_ctx->data) {
        AVBufferRef *device = NULL, *from = ((AVHWFramesContext *)frame->hw_frames_ctx->data)->device_ref;
        av_buffer_unref(&c->source); av_buffer_unref(&c->mapped);
        pthread_mutex_lock(&lock);
        if (!partner || !partner_of || partner_of->data != from->data) {
            int level = av_log_get_level(); av_log_set_level(AV_LOG_QUIET);
            bw_vulkan_enter();
            av_buffer_unref(&partner); av_buffer_unref(&partner_of);
            if (av_hwdevice_ctx_create_derived(&partner, AV_HWDEVICE_TYPE_VULKAN, from, 0) >= 0) partner_of = av_buffer_ref(from);
            bw_vulkan_leave();
            av_log_set_level(level);
        }
        if (partner) device = av_buffer_ref(partner);
        pthread_mutex_unlock(&lock);
        if (!device) return NULL;
        int made = av_hwframe_ctx_create_derived(&c->mapped, AV_PIX_FMT_VULKAN, device, frame->hw_frames_ctx, AV_HWFRAME_MAP_READ);
        av_buffer_unref(&device);
        if (made < 0 || !(c->source = av_buffer_ref(frame->hw_frames_ctx))) return NULL;
    }
    AVFrame *result = av_frame_alloc();
    if (!result) return NULL;
    result->format = AV_PIX_FMT_VULKAN; result->hw_frames_ctx = av_buffer_ref(c->mapped);
    if (!result->hw_frames_ctx || av_hwframe_map(result, frame, AV_HWFRAME_MAP_READ) < 0) av_frame_free(&result);
    return result;
}
static int record(BWCopier *c, AVVkFrame *image, const BWSharedPicture *to, const int32_t area[4]) {
    const Functions *vk = &c->vk; int images = image->img[1] ? 2 : 1;
    VkCommandBufferBeginInfo begin = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT};
    if (vk->ResetCommandPool(c->vulkan->act_dev, c->pool, 0) < 0 || vk->BeginCommandBuffer(c->commands, &begin) < 0) return 0;
    VkImageMemoryBarrier2 ready[2];
    for (int i = 0; i < images; ++i) {
        int moves = image->queue_family[i] != VK_QUEUE_FAMILY_IGNORED && image->queue_family[i] != c->family;
        ready[i] = (VkImageMemoryBarrier2){.sType = VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, .srcStageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT,
            .srcAccessMask = VK_ACCESS_2_MEMORY_WRITE_BIT, .dstStageMask = VK_PIPELINE_STAGE_2_COPY_BIT, .dstAccessMask = VK_ACCESS_2_TRANSFER_READ_BIT,
            .oldLayout = image->layout[i], .newLayout = VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL,
            .srcQueueFamilyIndex = moves ? image->queue_family[i] : VK_QUEUE_FAMILY_IGNORED, .dstQueueFamilyIndex = moves ? c->family : VK_QUEUE_FAMILY_IGNORED,
            .image = image->img[i], .subresourceRange = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1}};
        if (moves) image->queue_family[i] = c->family;
        image->layout[i] = VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL; image->access[i] = VK_ACCESS_2_TRANSFER_READ_BIT;
    }
    VkDependencyInfo before = {.sType = VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = (uint32_t)images, .pImageMemoryBarriers = ready};
    vk->CmdPipelineBarrier2(c->commands, &before);
    bw_slots_copy(&c->slots, c->commands, image->img, images, 0, to, area);
    return vk->EndCommandBuffer(c->commands) >= 0;
}
static int run(BWCopier *c, AVFrame *frame, const BWSharedPicture *to, const int32_t area[4]) {
    AVHWFramesContext *frames = (AVHWFramesContext *)frame->hw_frames_ctx->data; AVVulkanFramesContext *about = frames->hwctx;
    AVVkFrame *image = (AVVkFrame *)frame->data[0]; int images = image->img[1] ? 2 : 1, sent = 0;
    about->lock_frame(frames, image);
    if (record(c, image, to, area)) {
        VkSemaphoreSubmitInfo wait[2], done[2];
        for (int i = 0; i < images; ++i) {
            wait[i] = (VkSemaphoreSubmitInfo){.sType = VK_STRUCTURE_TYPE_SEMAPHORE_SUBMIT_INFO, .semaphore = image->sem[i], .value = image->sem_value[i], .stageMask = VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT};
            done[i] = wait[i]; ++done[i].value;
        }
        VkCommandBufferSubmitInfo commands = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = c->commands};
        VkSubmitInfo2 info = {.sType = VK_STRUCTURE_TYPE_SUBMIT_INFO_2, .waitSemaphoreInfoCount = (uint32_t)images, .pWaitSemaphoreInfos = wait, .commandBufferInfoCount = 1,
            .pCommandBufferInfos = &commands, .signalSemaphoreInfoCount = (uint32_t)images, .pSignalSemaphoreInfos = done};
        AVHWDeviceContext *device = (AVHWDeviceContext *)c->device->data;
        c->vk.ResetFences(c->vulkan->act_dev, 1, &c->fence);
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
        if (c->vulkan->lock_queue) c->vulkan->lock_queue(device, c->family, 0);
        sent = c->vk.QueueSubmit2(c->queue, 1, &info, c->fence) >= 0;
        if (c->vulkan->unlock_queue) c->vulkan->unlock_queue(device, c->family, 0);
#pragma GCC diagnostic pop
        if (sent) for (int i = 0; i < images; ++i) ++image->sem_value[i];
    }
    about->unlock_frame(frames, image);
    // A device that takes this long has failed, and will not write any more.
    return sent && c->vk.WaitForFences(c->vulkan->act_dev, 1, &c->fence, VK_TRUE, 10000000000u) == VK_SUCCESS;
}
BWSharedPicture *bw_copier_copy(BWCopier *c, AVFrame *frame, int32_t *deep, int *failed) {
    *failed = 1;
    if (!frame->hw_frames_ctx || (frame->format != AV_PIX_FMT_VULKAN && frame->format != AV_PIX_FMT_VAAPI)) return NULL;
    const AVHWFramesContext *frames = (const AVHWFramesContext *)frame->hw_frames_ctx->data;
    size_t bytes = frames->sw_format == AV_PIX_FMT_NV12 ? 1 : frames->sw_format == AV_PIX_FMT_P010 ? 2 : 0;
    const int32_t area[4] = {(int32_t)frame->crop_left, (int32_t)frame->crop_top, frame->width, frame->height};
    if (!bytes || area[0] % 2 || area[1] % 2 || area[2] < 1 || area[3] < 1 || area[0] + area[2] > frames->width || area[1] + area[3] > frames->height) return NULL;
    AVFrame *mapped = frame->format == AV_PIX_FMT_VAAPI ? map(c, frame) : NULL, *source = mapped ? mapped : frame;
    BWSharedPicture *to = NULL; AVBufferRef *kept = NULL;
    if (source->format != AV_PIX_FMT_VULKAN || !enter(c, ((AVHWFramesContext *)source->hw_frames_ctx->data)->device_ref) ||
        !(to = bw_slots_take(&c->slots, area, bytes))) goto end;
    if (!run(c, source, to, area) || !(kept = use_picture(to))) { to = NULL; goto end; }
    av_buffer_unref(&frame->hw_frames_ctx);
    for (int i = 0; i < AV_NUM_DATA_POINTERS; ++i) { av_buffer_unref(&frame->buf[i]); frame->data[i] = NULL; frame->linesize[i] = 0; }
    frame->buf[0] = kept; frame->data[0] = to->data; frame->crop_left = frame->crop_top = 0;
    *deep = bytes == 2; *failed = 0;
end:
    av_frame_free(&mapped);
    return to;
}
