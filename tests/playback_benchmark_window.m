#import <AppKit/AppKit.h>
// A 4K drawable can exceed the desktop's usable height. Keep its requested
// size instead of letting AppKit silently clamp it to the current screen.
// It remains a real window/layer; the desktop may clip part of the window.
@interface BWBenchmarkWindow : NSWindow
@end
@implementation BWBenchmarkWindow
- (NSRect)constrainFrameRect:(NSRect)frameRect toScreen:(NSScreen *)screen { return frameRect; }
@end
#define NSWindow BWBenchmarkWindow
#define bw_window_open bw_benchmark_native_open
#define bw_window_close bw_benchmark_native_close
#define bw_window_poll_event bw_benchmark_native_poll
#define bw_window_present bw_benchmark_native_present
#define bw_window_redraw bw_benchmark_native_redraw
#define bw_window_complete bw_benchmark_native_complete
#include "../native/window.m"
#undef NSWindow
#undef bw_window_open
#undef bw_window_close
#undef bw_window_poll_event
#undef bw_window_present
#undef bw_window_redraw
#undef bw_window_complete
#include <mach/mach.h>
#include <mach/mach_time.h>
#include <stdlib.h>

static struct {
    double opened, continuous_opened, started, duration, last_poll, max_poll_gap, request_time;
    int width, height, current_width, current_height, controls, next_action, pending, completed, deadline, interference;
    uint64_t frames, redraws, shown_frames, shown_redraws, intermediate_peak, resource_peak, request_sequence, submit_sequence;
    uint64_t pending_sequences[2];
    NSUInteger sequence_head, sequence_count;
} bench;
static const char *actions[] = {"resize-small", "resize-restore", "seek-forward", "seek-back", "speed-up", "speed-reset"};
static const double action_times[] = {.15, .25, .40, .55, .70, .85};
static double continuous_time(void) {
    static mach_timebase_info_data_t units;
    if (!units.denom) mach_timebase_info(&units);
    return mach_continuous_time() * (double)units.numer / units.denom / 1e9;
}
static int setting(const char *name, int fallback, int low, int high) {
    const char *value = getenv(name);
    if (!value) return fallback;
    char *end = NULL;
    long number = strtol(value, &end, 10);
    if (!*value || *end || number < low || number > high) return -1;
    return (int)number;
}
static void resize_window(BWWindow *handle, int width, int height) {
    BWWindowState *s = state(handle);
    double scale = s->window.backingScaleFactor;
    [s->window setContentSize:NSMakeSize(width / scale, height / scale)];
    bench.current_width = width; bench.current_height = height;
    s->needs_redraw = YES;
}
BWWindow *bw_window_open(void) {
    bench.duration = setting("BULGAWATCH_BENCHMARK_SECONDS", 30, 2, 3600);
    bench.width = setting("BULGAWATCH_BENCHMARK_WIDTH", 1920, 64, 7680);
    bench.height = setting("BULGAWATCH_BENCHMARK_HEIGHT", 1080, 64, 4320);
    bench.controls = setting("BULGAWATCH_BENCHMARK_CONTROLS", 0, 0, 1);
    bench.pending = -1;
    if (bench.duration < 0 || bench.width < 0 || bench.height < 0 || bench.controls < 0) {
        fail(@"Invalid playback benchmark settings"); return NULL;
    }
    bench.opened = CACurrentMediaTime();
    bench.continuous_opened = continuous_time();
    BWWindow *handle = bw_benchmark_native_open();
    if (handle) {
        NSWindow *window = state(handle)->window;
        window.collectionBehavior |= NSWindowCollectionBehaviorMoveToActiveSpace;
        window.level = NSFloatingWindowLevel;
        resize_window(handle, bench.width, bench.height);
        [window orderFrontRegardless];
    }
    return handle;
}
static void check_window(BWWindow *handle) {
    BWWindowMetrics metrics = bw_window_metrics(handle);
    if (!bench.interference && bench.started && !(state(handle)->window.occlusionState & NSWindowOcclusionStateVisible)) {
        bench.interference = 1;
        fprintf(stderr, "[benchmark] section=error reason=window-occluded\n");
    }
    if (!bench.interference && (metrics.pixel_width != bench.current_width || metrics.pixel_height != bench.current_height ||
        state(handle)->window.miniaturized || !state(handle)->window.visible)) {
        bench.interference = 1;
        fprintf(stderr, "[benchmark] section=error reason=unexpected-window-change\n");
    }
}
static void observed(BWWindow *handle, int presented) {
    double now = CACurrentMediaTime();
    check_window(handle);
    if (presented && !bench.started) {
        bench.started = now; bench.last_poll = now;
        BWWindowMetrics m = bw_window_metrics(handle);
        fprintf(stderr, "[benchmark] section=start startup_ms=%.3f output_width=%d output_height=%d scale=%.2f controls=%d seconds=%.0f\n",
            1000 * (now - bench.opened), m.pixel_width, m.pixel_height, m.scale, bench.controls, bench.duration);
    }
    if (presented) ++bench.shown_frames; else ++bench.shown_redraws;
    uint64_t bytes = bw_window_render_stats(handle).intermediate_bytes;
    if (bytes > bench.intermediate_peak) bench.intermediate_peak = bytes;
    if (bench.pending >= 0 && bench.pending_sequences[bench.sequence_head] > bench.request_sequence && (presented || bench.pending < 2)) {
        BWWindowMetrics m = bw_window_metrics(handle);
        fprintf(stderr, "[benchmark] section=control action=%s latency_ms=%.3f output_width=%d output_height=%d\n",
            actions[bench.pending], 1000 * (now - bench.request_time), m.pixel_width, m.pixel_height);
        bench.pending = -1; ++bench.completed;
    }
}
int32_t bw_window_present(BWWindow *handle, const BWVideoFrame *frame) {
    int32_t result = bw_benchmark_native_present(handle, frame);
    if (result == 0) {
        ++bench.frames;
        bench.pending_sequences[(bench.sequence_head + bench.sequence_count++) % 2] = ++bench.submit_sequence;
        BWRenderStats stats = bw_window_render_stats(handle);
        bench.resource_peak = MAX(bench.resource_peak, stats.resource_bytes);
        bench.intermediate_peak = MAX(bench.intermediate_peak, stats.intermediate_bytes);
    }
    return result;
}
int32_t bw_window_redraw(BWWindow *handle) {
    int32_t result = bw_benchmark_native_redraw(handle);
    if (result == 0) {
        ++bench.redraws;
        bench.pending_sequences[(bench.sequence_head + bench.sequence_count++) % 2] = ++bench.submit_sequence;
        BWRenderStats stats = bw_window_render_stats(handle);
        bench.resource_peak = MAX(bench.resource_peak, stats.resource_bytes);
        bench.intermediate_peak = MAX(bench.intermediate_peak, stats.intermediate_bytes);
    }
    return result;
}
BWPresentation bw_window_complete(BWWindow *handle) {
    BWPresentation result = bw_benchmark_native_complete(handle);
    if (result.kind > 0) {
        if (result.displayed) observed(handle, result.kind == BW_PRESENT_VIDEO);
        bench.sequence_head = (bench.sequence_head + 1) % 2; --bench.sequence_count;
    }
    BWRenderStats stats = bw_window_render_stats(handle);
    bench.resource_peak = MAX(bench.resource_peak, stats.resource_bytes);
    return result;
}
BWEvent bw_window_poll_event(BWWindow *handle, double timeout) {
    check_window(handle);
    double continuous = continuous_time();
    double now = CACurrentMediaTime();
    // CACurrentMediaTime excludes system sleep; the continuous clock includes
    // it. Audio/display devices can stop in dark wake, invalidating the run.
    // Sample uptime last so preemption between reads cannot look like sleep.
    double suspended = (continuous - bench.continuous_opened) - (now - bench.opened);
    if (suspended > .25) {
        fprintf(stderr, "[benchmark] section=error reason=system-sleep sleep_s=%.3f\n", suspended);
        return (BWEvent){BW_EVENT_QUIT, 0, 0};
    }
    if (bench.started) {
        bench.max_poll_gap = fmax(bench.max_poll_gap, now - bench.last_poll); bench.last_poll = now;
        if (now - bench.started >= bench.duration) {
            bench.deadline = 1; return (BWEvent){BW_EVENT_QUIT, 0, 0};
        }
        if (bench.controls && bench.next_action < 6 && now - bench.started >= bench.duration * action_times[bench.next_action]) {
            if (bench.pending >= 0) {
                fprintf(stderr, "[benchmark] section=missed action=%s\n", actions[bench.pending]);
            }
            int action = bench.next_action++;
            bench.pending = action; bench.request_time = now; bench.request_sequence = bench.submit_sequence;
            if (action < 2) {
                resize_window(handle, action ? bench.width : bench.width / 2, action ? bench.height : bench.height / 2);
                return (BWEvent){BW_EVENT_METRICS, 0, 0};
            }
            const int events[] = {BW_EVENT_FORWARD, BW_EVENT_BACK, BW_EVENT_SPEED_UP, BW_EVENT_SPEED_RESET};
            return (BWEvent){events[action - 2], 0, 0};
        }
    } else if (now - bench.opened > 30) {
        fprintf(stderr, "[benchmark] section=error reason=startup-timeout\n");
        return (BWEvent){BW_EVENT_QUIT, 0, 0};
    }
    BWEvent event = bw_benchmark_native_poll(handle, timeout);
    if (!bench.interference && event.kind > BW_EVENT_QUIT && event.kind <= BW_EVENT_OSD) {
        bench.interference = 1;
        fprintf(stderr, "[benchmark] section=error reason=external-command\n");
    }
    return event;
}
void bw_window_close(BWWindow *handle) {
    mach_task_basic_info_data_t memory = {0};
    mach_msg_type_number_t count = MACH_TASK_BASIC_INFO_COUNT;
    int valid = task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&memory, &count) == KERN_SUCCESS;
    double elapsed = bench.started ? CACurrentMediaTime() - bench.started : 0;
    fprintf(stderr, "[benchmark] section=final deadline=%d elapsed_s=%.6f presents=%llu redraws=%llu controls_completed=%d controls_expected=%d poll_gap_max_ms=%.3f rss_valid=%d rss_peak_bytes=%llu intermediate_peak_bytes=%llu resource_peak_bytes=%llu shown_frames=%llu shown_redraws=%llu\n",
        bench.deadline, elapsed, (unsigned long long)bench.frames, (unsigned long long)bench.redraws, bench.completed, bench.controls ? 6 : 0,
        bench.max_poll_gap * 1000, valid, (unsigned long long)memory.resident_size_max, (unsigned long long)bench.intermediate_peak, (unsigned long long)bench.resource_peak, (unsigned long long)bench.shown_frames, (unsigned long long)bench.shown_redraws);
    bw_benchmark_native_close(handle);
}

void bw_media_open(void) {}
void bw_media_video(const char *title, double duration, int32_t previous, int32_t next) { (void)title; (void)duration; (void)previous; (void)next; }
void bw_media_state(double position, double rate, int32_t playing) { (void)position; (void)rate; (void)playing; }
BWEvent bw_media_poll(void) { return (BWEvent){0}; }
void bw_media_close(void) {}
int32_t bw_cover(const char *path, uint8_t *planes, const uint8_t *cover, int32_t cover_width, int32_t cover_height) { (void)path; (void)planes; (void)cover; (void)cover_width; (void)cover_height; return BW_FAILED; }
