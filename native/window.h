#ifndef BULGAWATCH_WINDOW_H
#define BULGAWATCH_WINDOW_H
#include <stdint.h>
#include "status.h"
#include "video.h"
#include "now_playing.h"
typedef struct BWWindow BWWindow;
typedef struct BWHdrMetadata { double max_cll, max_fall, mastering_min, mastering_max; } BWHdrMetadata;
typedef struct BWVideoFrame {
    const uint8_t *planes[3];
    int32_t strides[3];
    video_Main_ColorParameters color;
    double display_aspect;
    BWHdrMetadata hdr;
    void *surface;
    int32_t left, top;
} BWVideoFrame;
typedef struct BWExtent { int32_t width, height; } BWExtent;
typedef struct BWRenderPass { int32_t kind, axis, width, height, row_offset; float antiring; int32_t taps; } BWRenderPass;
#define BW_ROW(taps) (((taps) + 4) / 4 * 4)
static inline int bw_weights_fit(const BWRenderPass *p, int32_t count) {
    int64_t at = p->row_offset, size = p->axis ? p->height : p->width;
    return p->kind == 1 ? at >= 0 && at % 4 == 0 && p->taps >= 3 && p->taps <= count && at + size * BW_ROW((int64_t)p->taps) <= count :
        p->kind == 5 ? at == 0 && count == 120 : p->kind != 6 || (at >= 0 && at + 12 <= count);
}
typedef struct BWStageTiming { double seconds, max_seconds; uint64_t samples; } BWStageTiming;
typedef struct BWDisplayStats {
    uint64_t enabled, requests, presented, video_presented, skipped, invalid, pending, untracked, stale, reordered, jitter_over_8ms;
    BWStageTiming latency, gpu_latency, interval, jitter;
} BWDisplayStats;
typedef struct BWRenderStats {
    double gpu_seconds, gpu_max_seconds;
    uint64_t gpu_samples, passes, video_passes, intermediate_bytes;
    double source_peak;
    int32_t peak_source, hdr;
    double upload_seconds, upload_max_seconds;
    uint64_t upload_samples;
    BWStageTiming drawable, encode, submit, wait;
    uint64_t drawable_misses, drawable_stale, drawable_pending, surface_skips;
    BWStageTiming completion;
    uint64_t in_flight, in_flight_peak, gpu_busy, completed, shown, stale, failed, resource_bytes;
    uint64_t frame_limit;
    BWDisplayStats display;
} BWRenderStats;
enum { BW_PRESENT_FAILED = BW_FAILED, BW_PRESENT_NONE = 0, BW_PRESENT_VIDEO = 1, BW_PRESENT_REDRAW = 2 };
// time is CLOCK_MONOTONIC at the CPU presentation request after GPU completion,
// matching Yugo system.Clock.monotonic, not Core Animation uptime or scanout.
// Tags are copied at submit.
typedef struct BWPresentation {
    double time, pts, speed;
    int64_t generation;
    int32_t kind, displayed, paused;
} BWPresentation;
void bw_window_frame_timing(BWWindow *window, double pts, int64_t generation, double speed, int32_t paused);
BWPresentation bw_window_complete(BWWindow *window);
int32_t bw_window_frame_limit(BWWindow *window, int32_t frames);
void bw_window_display_feedback(BWWindow *window, int32_t enabled);
int32_t bw_window_pending(BWWindow *window);
void bw_window_invalidate(BWWindow *window, int32_t clear_video);
enum { BW_RENDER_PROFILE_SLOTS = 59, BW_MAX_SHADER_HOOKS = 8 };
enum { BW_PASS_DEBAND_COLOR = 1, BW_PASS_DEBAND_CB, BW_PASS_DEBAND_CR,
       BW_PASS_COLOR, BW_PASS_BILINEAR, BW_PASS_FILTER, BW_PASS_TONE,
       BW_PASS_COMPOSITION, BW_PASS_OUTPUT_NONE, BW_PASS_OUTPUT_ORDERED, BW_PASS_OUTPUT_BLUE,
       BW_PASS_UNPACK_Y, BW_PASS_UNPACK_CB, BW_PASS_UNPACK_CR, BW_PASS_HOOK, BW_PASS_HDR_MEASURE, BW_PASS_HDR_REDUCE, BW_PASS_HDR_ADAPT, BW_PASS_LUT, BW_PASS_EWA, BW_PASS_SIGMOID, BW_PASS_OUTPUT_FLOAT };
typedef struct BWRenderPassStats {
    int32_t kind, axis, width, height;
    uint64_t invocations, samples;
    double gpu_seconds, gpu_max_seconds, vertex_seconds, fragment_seconds;
} BWRenderPassStats;
int32_t bw_window_profile(BWWindow *window, int32_t enabled);
const char *bw_window_profile_reason(BWWindow *window);
BWRenderPassStats bw_window_pass_stats(BWWindow *window, int32_t slot);
int32_t bw_window_render_plan(BWWindow *window, const BWRenderPass *passes, int32_t count,
    const float *weights, int32_t weight_count);
typedef struct BWQualityOptions {
    float strength, grain;
    int32_t radius, cubic, output;
    double percentile;
} BWQualityOptions;
int32_t bw_window_quality(BWWindow *window, BWQualityOptions options);
int32_t bw_window_hdr_adaptive(BWWindow *window, int32_t enabled);
int32_t bw_window_tone(BWWindow *window, const video_Main_ToneParameters *parameters, int32_t peak_source);
int32_t bw_window_deband(BWWindow *window, int32_t enabled);
int32_t bw_window_shader(BWWindow *window, const char *path, float p0, float p1, float p2, float p3);
int32_t bw_window_lut(BWWindow *window, const float *rgba, int32_t size, video_Main_LutParameters parameters);
int32_t bw_window_lut_settings(BWWindow *window, int32_t enabled, float strength);
int32_t bw_window_shader_toggle(BWWindow *window);
int32_t bw_window_shader_reload(BWWindow *window);
int32_t bw_window_shader_poll(BWWindow *window);
BWRenderStats bw_window_render_stats(BWWindow *window);
typedef struct BWWindowMetrics {
    double width, height, scale;
    int32_t pixel_width, pixel_height;
} BWWindowMetrics;
typedef struct BWOsdPrimitive { video_Main_OsdParameters p; } BWOsdPrimitive;
typedef struct BWOverlayImage {
    const uint8_t *mask;
    int32_t width, height, stride, x, y;
    uint32_t color;
} BWOverlayImage;
BWExtent bw_window_extent(BWWindow *window, double aspect);
int32_t bw_window_overlay(BWWindow *window, const BWOverlayImage *images, int32_t count,
                          int32_t canvas_width, int32_t canvas_height);
enum { BW_EVENT_NONE, BW_EVENT_QUIT, BW_EVENT_PAUSE, BW_EVENT_BACK,
       BW_EVENT_FORWARD, BW_EVENT_FULLSCREEN, BW_EVENT_VOLUME_UP, BW_EVENT_VOLUME_DOWN, BW_EVENT_MUTE, BW_EVENT_SUBTITLES,
       BW_EVENT_SUB_EARLIER, BW_EVENT_SUB_LATER, BW_EVENT_SUB_RESET,
       BW_EVENT_SPEED_DOWN, BW_EVENT_SPEED_UP, BW_EVENT_SPEED_RESET, BW_EVENT_PITCH,
       BW_EVENT_DEBAND, BW_EVENT_OSD, BW_EVENT_POINTER_MOVE, BW_EVENT_POINTER_DOWN, BW_EVENT_POINTER_DRAG,
       BW_EVENT_POINTER_UP, BW_EVENT_POINTER_LEAVE, BW_EVENT_POINTER_CANCEL, BW_EVENT_METRICS, BW_EVENT_SHADER_TOGGLE, BW_EVENT_SHADER_RELOAD, BW_EVENT_LUT_TOGGLE, BW_EVENT_LUT_DOWN, BW_EVENT_LUT_UP, BW_EVENT_AUDIO_TRACK, BW_EVENT_RESTART, BW_EVENT_SUBTITLE_TRACK, BW_EVENT_NEXT, BW_EVENT_PREVIOUS,
       BW_EVENT_MEDIA_PLAY, BW_EVENT_MEDIA_PAUSE, BW_EVENT_MEDIA_SEEK,
       BW_EVENT_MENU_SPEED, BW_EVENT_MENU_AUDIO,
       BW_EVENT_OPEN,
       BW_EVENT_SKIP,
       BW_EVENT_FRAME_NEXT, BW_EVENT_FRAME_BACK, BW_EVENT_LOOP,
       BW_EVENT_SUB_LARGER, BW_EVENT_SUB_SMALLER, BW_EVENT_SUB_UP, BW_EVENT_SUB_DOWN, BW_EVENT_SUB_STYLE_RESET,
       BW_EVENT_AUDIO_EARLIER, BW_EVENT_AUDIO_LATER, BW_EVENT_AUDIO_RESET,
       BW_EVENT_SCREENSHOT, BW_EVENT_SCREENSHOT_PLAIN,
       BW_EVENT_SCREENSHOT_DONE,
       BW_EVENT_CLEAR_RECENT };
typedef struct BWMenuState {
    int32_t ready, paused, previous, next, preserve_pitch;
    int32_t audio, muted, audio_stream, track_count;
    int32_t subtitles, subtitles_visible, deband, lut;
    int32_t effects, fullscreen;
    int32_t loop;
    double speed;
} BWMenuState;
BWWindow *bw_window_open(void);
BWWindow *bw_renderer_open(int32_t width, int32_t height);
void bw_window_reset_render_stats(BWWindow *window);
void bw_window_close(BWWindow *window);
void bw_window_loading(BWWindow *window, int32_t stage);
int32_t bw_window_scaler(BWWindow *window, int32_t mode);
int32_t bw_window_dither(BWWindow *window, int32_t mode);
int32_t bw_window_poll(BWWindow *window, double timeout_seconds);
BWEvent bw_window_poll_event(BWWindow *window, double timeout_seconds);
BWWindowMetrics bw_window_metrics(BWWindow *window);
int32_t bw_window_osd_shapes(BWWindow *window, const BWOsdPrimitive *items, int32_t count, int32_t notice);
int32_t bw_window_osd_labels(BWWindow *window, const BWOverlayImage *images, int32_t count,
                             int32_t width, int32_t height);
int32_t bw_window_osd_text(BWWindow *window, const BWOverlayImage *images, int32_t count,
                           int32_t width, int32_t height);
void bw_window_osd_opacity(BWWindow *window, float opacity);
void bw_window_osd_text_opacity(BWWindow *window, float opacity);
// Drain completions even while paused or at EOF. Window submissions are asynchronous.
// Reserve a slot before changing per-frame state. A retry (1) leaves the frame
// unconsumed. Offscreen submissions finish synchronously.
int32_t bw_window_ready(BWWindow *window);
int32_t bw_window_present(BWWindow *window, const BWVideoFrame *frame);
int32_t bw_window_takes_surfaces(BWWindow *window);
int32_t bw_window_redraw(BWWindow *window);
int32_t bw_window_fullscreen(BWWindow *window);
void bw_window_keep_awake(BWWindow *window, int32_t active);
void bw_window_hide_pointer(BWWindow *window);
void bw_window_subtitle_delay(BWWindow *window, int64_t milliseconds);
void bw_window_menu(BWWindow *window, BWMenuState state);
void bw_window_menu_track(BWWindow *window, int32_t position, int32_t index, const char *label);
// AppKit runs its own loop while a menu is open or the window is being resized.
// The callback then runs repeatedly inside bw_window_poll_event, so that the video
// goes on. The event is a metrics change or nothing. It must not poll events itself.
typedef void (*BWTick)(void *context, BWEvent event);
void bw_window_recent(BWWindow *window, int32_t index, const char *path, int32_t percent);
int32_t bw_window_capture(BWWindow *window, int32_t width, int32_t height);
int32_t bw_window_capture_save(BWWindow *window, const char *folder, const char *name);
enum { BW_COVER_WIDTH = 1920, BW_COVER_HEIGHT = 1080 };
int32_t bw_cover(const char *path, uint8_t *planes, const uint8_t *cover, int32_t cover_width, int32_t cover_height);
const char *bw_window_opened(BWWindow *window, int32_t index);
void bw_window_ticker(BWWindow *window, BWTick tick, void *context);
void bw_window_name(BWWindow *window, const char *name);
void bw_window_speed(BWWindow *window, double speed, int32_t preserve_pitch);
const char *bw_window_error(void);
#endif
