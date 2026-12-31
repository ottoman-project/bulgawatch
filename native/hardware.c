#include "hardware.h"
#include <libavutil/hwcontext.h>
#include <libavutil/log.h>
#include <libavutil/mem.h>
#include <libavutil/pixdesc.h>
#include <pthread.h>
#ifdef __linux__
#include <string.h>
#include "linux/hardware_copy.h"
#include "linux/vulkan_instance.h"
#else
static void bw_vulkan_enter(void) {}
static void bw_vulkan_leave(void) {}
#endif

typedef struct Hardware {
    enum AVPixelFormat format; int32_t all, refused;
#ifdef __linux__
    BWCopier *copier; int copies_fail;
#endif
} Hardware;

// Opening a Vulkan device takes most of a second, so devices stay open for the videos that follow.
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static struct { AVBufferRef *device; enum AVPixelFormat format; } kept[2];

static int32_t prepare(AVCodecContext *codec, AVBufferRef *device, enum AVPixelFormat format) {
    AVBufferRef *frames = NULL;
    if (!device || avcodec_get_hw_frames_parameters(codec, device, format, &frames) < 0) return 0;
    if (av_hwframe_ctx_init(frames) < 0) { av_buffer_unref(&frames); return 0; }
    av_buffer_unref(&codec->hw_frames_ctx);
    codec->hw_frames_ctx = frames;
    return 1;
}
static int32_t try_device(AVCodecContext *codec, enum AVHWDeviceType type, const char *name, enum AVPixelFormat format) {
    Hardware *h = codec->opaque; AVBufferRef *device = NULL; int slot = format == AV_PIX_FMT_VULKAN;
    int level = av_log_get_level();
    av_log_set_level(AV_LOG_QUIET);
    if (slot) bw_vulkan_enter();
    pthread_mutex_lock(&lock);
    if (!kept[slot].device && av_hwdevice_ctx_create(&kept[slot].device, type, name, NULL, 0) >= 0) kept[slot].format = format;
    if (kept[slot].device) device = av_buffer_ref(kept[slot].device);
    pthread_mutex_unlock(&lock);
    if (slot) bw_vulkan_leave();
    int32_t ready = prepare(codec, device, format);
    av_log_set_level(level);
    av_buffer_unref(&device);
    if (ready) h->format = format;
    return ready;
}

#ifdef __linux__
static int32_t search_vulkan(enum AVCodecID id, char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE]) {
    VkVideoCodecOperationFlagsKHR wanted = id == AV_CODEC_ID_H264 ? VK_VIDEO_CODEC_OPERATION_DECODE_H264_BIT_KHR :
        id == AV_CODEC_ID_HEVC ? VK_VIDEO_CODEC_OPERATION_DECODE_H265_BIT_KHR :
#ifdef VK_KHR_video_decode_vp9
        id == AV_CODEC_ID_VP9 ? VK_VIDEO_CODEC_OPERATION_DECODE_VP9_BIT_KHR :
#endif
        0;
    VkInstance instance = wanted ? bw_vulkan()->instance : VK_NULL_HANDLE; int32_t found = 0;
    VkPhysicalDevice devices[16]; uint32_t count = 16;
    if (!instance || vkEnumeratePhysicalDevices(instance, &count, devices) < 0) count = 0;
    for (uint32_t i = 0; i < count && !found; ++i) {
        VkPhysicalDeviceProperties about; vkGetPhysicalDeviceProperties(devices[i], &about);
        if (about.apiVersion < VK_API_VERSION_1_3) continue;
        VkQueueFamilyVideoPropertiesKHR video[32]; VkQueueFamilyProperties2 families[32]; uint32_t kinds = 32;
        for (int k = 0; k < 32; ++k) {
            video[k] = (VkQueueFamilyVideoPropertiesKHR){.sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_VIDEO_PROPERTIES_KHR};
            families[k] = (VkQueueFamilyProperties2){.sType = VK_STRUCTURE_TYPE_QUEUE_FAMILY_PROPERTIES_2, .pNext = &video[k]};
        }
        vkGetPhysicalDeviceQueueFamilyProperties2(devices[i], &kinds, families);
        for (uint32_t k = 0; k < kinds; ++k)
            found |= (families[k].queueFamilyProperties.queueFlags & VK_QUEUE_VIDEO_DECODE_BIT_KHR) && (video[k].videoCodecOperations & wanted);
        if (found) memcpy(name, about.deviceName, VK_MAX_PHYSICAL_DEVICE_NAME_SIZE);
    }
    return found;
}
static int32_t find_vulkan(enum AVCodecID id, char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE]) {
    pthread_mutex_lock(&lock);
    int32_t open = kept[1].device != NULL;
    pthread_mutex_unlock(&lock);
    return open || search_vulkan(id, name);
}
#endif

static int32_t offers(const enum AVPixelFormat *formats, enum AVPixelFormat wanted) {
    for (; *formats != AV_PIX_FMT_NONE; ++formats) if (*formats == wanted) return 1;
    return 0;
}
static int32_t suits(const AVCodecContext *codec, enum AVPixelFormat soft, int32_t all) {
    int32_t plain = soft == AV_PIX_FMT_YUV420P || soft == AV_PIX_FMT_YUVJ420P || soft == AV_PIX_FMT_YUV420P10;
    return plain && (all || (int64_t)codec->width * codec->height >= 640 * 360);
}
// A decoder can retry format selection with the failed hardware format removed.
static enum AVPixelFormat choose(AVCodecContext *codec, const enum AVPixelFormat *formats) {
    Hardware *h = codec->opaque; enum AVPixelFormat soft = codec->sw_pix_fmt;
    if (suits(codec, soft, h->all)) {
#ifdef __APPLE__
        if (offers(formats, AV_PIX_FMT_VIDEOTOOLBOX) && try_device(codec, AV_HWDEVICE_TYPE_VIDEOTOOLBOX, NULL, AV_PIX_FMT_VIDEOTOOLBOX))
            return AV_PIX_FMT_VIDEOTOOLBOX;
#endif
#ifdef __linux__
        char name[VK_MAX_PHYSICAL_DEVICE_NAME_SIZE] = "";
        if (offers(formats, AV_PIX_FMT_VAAPI) && try_device(codec, AV_HWDEVICE_TYPE_VAAPI, NULL, AV_PIX_FMT_VAAPI)) return AV_PIX_FMT_VAAPI;
        if (offers(formats, AV_PIX_FMT_VULKAN) && find_vulkan(codec->codec_id, name) &&
            try_device(codec, AV_HWDEVICE_TYPE_VULKAN, name, AV_PIX_FMT_VULKAN)) return AV_PIX_FMT_VULKAN;
#endif
    }
    h->refused = 1;
    for (; *formats != AV_PIX_FMT_NONE; ++formats) {
        const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(*formats);
        if (d && !(d->flags & AV_PIX_FMT_FLAG_HWACCEL)) return *formats;
    }
    return AV_PIX_FMT_NONE;
}

int32_t bw_hardware_attach(AVCodecContext *codec, int32_t all) {
    if (codec->codec_id != AV_CODEC_ID_H264 && codec->codec_id != AV_CODEC_ID_HEVC && codec->codec_id != AV_CODEC_ID_VP9) return 0;
    if (codec->pix_fmt != AV_PIX_FMT_NONE && !suits(codec, codec->pix_fmt, all)) return 0;
    Hardware *h = av_mallocz(sizeof *h);
    if (!h) return AVERROR(ENOMEM);
    h->format = AV_PIX_FMT_NONE; h->all = all;
    codec->opaque = h; codec->get_format = choose;
    return 1;
}
int32_t bw_hardware_refused(const AVCodecContext *codec) {
    const Hardware *h = codec->opaque;
    return h && h->refused;
}
void bw_hardware_detach(AVCodecContext *codec, int32_t broken) {
    Hardware *h = codec ? codec->opaque : NULL;
    if (!h) return;
    if (broken) {
        bw_vulkan_enter();
        pthread_mutex_lock(&lock);
        for (int i = 0; i < 2; ++i) if (kept[i].device && kept[i].format == h->format) av_buffer_unref(&kept[i].device);
        pthread_mutex_unlock(&lock);
        bw_vulkan_leave();
    }
#ifdef __linux__
    bw_copier_close(h->copier);
#endif
    av_freep(&codec->opaque);
}
int32_t bw_hardware_read(AVFrame *to, const AVFrame *from) {
    if (!from->hw_frames_ctx) return AVERROR(EINVAL);
    if (from->format == AV_PIX_FMT_VIDEOTOOLBOX) {
        av_frame_unref(to);
        return av_hwframe_map(to, from, AV_HWFRAME_MAP_READ);
    }
    const AVHWFramesContext *frames = (const AVHWFramesContext *)from->hw_frames_ctx->data;
    if (!to->buf[0] || to->format != frames->sw_format || to->width != frames->width || to->height != frames->height) {
        av_frame_unref(to);
        to->format = frames->sw_format; to->width = frames->width; to->height = frames->height;
        int result = av_frame_get_buffer(to, 0);
        if (result < 0) return result;
    }
    return av_hwframe_transfer_data(to, from, 0);
}
void *bw_hardware_surface(AVCodecContext *codec, AVFrame *frame, int32_t *deep) {
#ifdef __linux__
    Hardware *h = codec->opaque;
    if (!h || h->copies_fail || (!h->copier && !(h->copier = bw_copier_open()))) return NULL;
    return bw_copier_copy(h->copier, frame, deep, &h->copies_fail);
#else
    (void)codec;
    if (frame->format != AV_PIX_FMT_VIDEOTOOLBOX || !frame->hw_frames_ctx) return NULL;
    enum AVPixelFormat soft = ((const AVHWFramesContext *)frame->hw_frames_ctx->data)->sw_format;
    *deep = soft == AV_PIX_FMT_P010;
    return soft == AV_PIX_FMT_NV12 || soft == AV_PIX_FMT_P010 ? frame->data[3] : NULL;
#endif
}
