#ifndef BULGAWATCH_LINUX_GPU_H
#define BULGAWATCH_LINUX_GPU_H
#include "linux.h"
typedef struct BWGpu BWGpu;
struct wl_display; struct wl_surface;
typedef struct BWScene {
    BWExtent size, video;
    const Masks *subtitles, *labels, *text;
    const Shapes *controls, *notice;
    float opacity, text_opacity;
} BWScene;
BWGpu *bw_gpu_open(struct wl_display *display, struct wl_surface *surface, const char *name, int32_t width, int32_t height);
void bw_gpu_close(BWGpu *g);
BWGpu *bw_window_gpu(BWWindow *window);
const char *bw_gpu_name(const BWGpu *g);
int32_t bw_gpu_ready(BWGpu *g, BWExtent size);
int32_t bw_gpu_find_faster(const BWGpu *g, char name[256]);
void bw_gpu_prepare(BWGpu *g);
int32_t bw_gpu_adopt(BWGpu *g, const BWGpu *from, const float *lut);
int32_t bw_gpu_draw(BWGpu *g, const BWVideoFrame *frame, const BWScene *scene, BWPresentation result);
BWPresentation bw_gpu_complete(BWGpu *g);
int32_t bw_gpu_pending(const BWGpu *g);
void bw_gpu_invalidate(BWGpu *g, int32_t clear_video);
int32_t bw_gpu_has_video(const BWGpu *g);
int32_t bw_gpu_capture(BWGpu *g, const BWScene *scene, uint8_t *pixels);
int32_t bw_gpu_quality(BWGpu *g, BWQualityOptions options);
int32_t bw_gpu_dither(BWGpu *g, int32_t mode);
int32_t bw_gpu_deband(BWGpu *g, int32_t enabled);
int32_t bw_gpu_hdr_adaptive(BWGpu *g, int32_t enabled);
int32_t bw_gpu_tone(BWGpu *g, const video_Main_ToneParameters *tone, int32_t peak_source);
int32_t bw_gpu_plan(BWGpu *g, const BWRenderPass *passes, int32_t count, const float *weights, int32_t weight_count);
int32_t bw_gpu_lut(BWGpu *g, const float *rgba, int32_t size, video_Main_LutParameters parameters);
int32_t bw_gpu_lut_settings(BWGpu *g, int32_t enabled, float strength);
int32_t bw_gpu_shader(BWGpu *g, const char *path, float p0, float p1, float p2, float p3);
int32_t bw_gpu_shader_toggle(BWGpu *g);
int32_t bw_gpu_shader_reload(BWGpu *g);
int32_t bw_gpu_shader_poll(BWGpu *g);
int32_t bw_gpu_frame_limit(BWGpu *g, int32_t frames);
int32_t bw_gpu_profile(BWGpu *g, int32_t enabled);
const char *bw_gpu_profile_reason(const BWGpu *g);
BWRenderPassStats bw_gpu_pass_stats(const BWGpu *g, int32_t slot);
BWRenderStats bw_gpu_stats(const BWGpu *g);
void bw_gpu_reset_stats(BWGpu *g);

typedef enum { BW_PRE_SCALE, BW_POST_SCALE, BW_DISPLAY } BWShaderStage;
typedef enum { BW_NO_AUX, BW_SOURCE_AUX, BW_STAGE_AUX } BWShaderAux;
typedef struct BWShaderPackage { BWShaderStage stage; BWShaderAux aux; int compute; uint32_t *code; size_t bytes; } BWShaderPackage;
int32_t bw_read_shader(const char *path, BWShaderPackage *package);
#endif
