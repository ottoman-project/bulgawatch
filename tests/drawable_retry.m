#import <AppKit/AppKit.h>
#import <Metal/Metal.h>
#import <QuartzCore/CAMetalLayer.h>
#include <stdatomic.h>
#include <unistd.h>
#include <assert.h>
static atomic_int fault, entered;
@interface BWDelayedLayer : CAMetalLayer
@end
@implementation BWDelayedLayer
- (id<CAMetalDrawable>)nextDrawable {
    int mode = atomic_exchange(&fault, 0);
    if (mode == 1) {
        atomic_store(&entered, mode); usleep(1000000); return nil;
    }
    id<CAMetalDrawable> result = [super nextDrawable];
    if (mode == 2) { atomic_store(&entered, mode); usleep(150000); }
    return result;
}
@end
#define CAMetalLayer BWDelayedLayer
#include "../native/window.m"
#undef CAMetalLayer

static double max_call;
static int redraw(BWWindow *handle) {
    double started = CACurrentMediaTime();
    int result = bw_window_redraw(handle);
    max_call = fmax(max_call, CACurrentMediaTime() - started);
    assert(result >= 0);
    return result;
}
static void drain(BWWindow *handle) {
    for (;;) {
        BWPresentation result = bw_window_complete(handle);
        assert(result.kind >= 0);
        if (!result.kind) return;
    }
}
static void pump(BWWindow *handle) {
    BWEvent event = bw_window_poll_event(handle, 0);
    if (event.kind == BW_EVENT_METRICS) bw_window_invalidate(handle, 0);
    drain(handle); usleep(2000);
}
static void recover(BWWindow *handle) {
    double deadline = CACurrentMediaTime() + 3;
    while (redraw(handle) == 1) { assert(CACurrentMediaTime() < deadline); pump(handle); }
}
static void settle(BWWindowState *s) {
    double deadline = CACurrentMediaTime() + 2;
    BWRenderStats stats = {0};
    do {
        assert(CACurrentMediaTime() < deadline);
        drain((BWWindow *)(__bridge void *)s);
        [s->drawables copyStats:&stats]; usleep(2000);
    } while (stats.drawable_pending || s->pending);
    [s->drawables invalidate];
}
int main(void) {
    __weak BWDrawableSource *source;
    @autoreleasepool {
        BWWindow *handle = bw_window_open();
        if (!handle) { fprintf(stderr, "%s\n", bw_window_error()); return 1; }
        BWWindowState *s = state(handle);
        pump(handle);
        atomic_store(&fault, 1);
        double started = CACurrentMediaTime();
        assert([s->layer nextDrawable] == nil);
        double blocking = CACurrentMediaTime() - started;
        assert(blocking >= .8);

        atomic_store(&entered, 0); atomic_store(&fault, 1);
        assert(redraw(handle) == 1);
        double deadline = CACurrentMediaTime() + 3;
        BWRenderStats stats;
        unsigned polls = 0;
        do {
            if (CACurrentMediaTime() >= deadline) {
                stats = bw_window_render_stats(handle);
                fprintf(stderr, "timeout visible=%d mini=%d occlusion=%lu entered=%d pending=%llu skips=%llu samples=%llu\n",
                    s->window.visible, s->window.miniaturized, (unsigned long)s->window.occlusionState, atomic_load(&entered),
                    (unsigned long long)stats.drawable_pending, (unsigned long long)stats.surface_skips, (unsigned long long)stats.drawable.samples);
            }
            assert(CACurrentMediaTime() < deadline);
            pump(handle); ++polls;
            stats = bw_window_render_stats(handle);
            assert(stats.submit.samples == 0 && stats.encode.samples == 0);
            if (!stats.drawable_misses) assert(redraw(handle) == 1);
        } while (!stats.drawable_misses);
        assert(stats.drawable_misses == 1 && stats.drawable.max_seconds >= .8 && polls > 20);
        double deferred_max = max_call;
        assert(deferred_max < .1);
        recover(handle);
        stats = bw_window_render_stats(handle);
        assert(stats.submit.samples == 1 && stats.wait.samples == 0 && stats.encode.samples == 1);

        settle(s);
        deadline = CACurrentMediaTime() + 2;
        while (bw_window_ready(handle) == 1) { assert(CACurrentMediaTime() < deadline); pump(handle); }
        assert(s->reserved_drawable && bw_window_ready(handle) == 0);
        assert(bw_window_render_stats(handle).submit.samples == 1);
        assert(redraw(handle) == 0 && !s->reserved_drawable);
        assert(bw_window_render_stats(handle).submit.samples == 2);

        settle(s);
        atomic_store(&entered, 0); atomic_store(&fault, 2);
        assert(redraw(handle) == 1);
        deadline = CACurrentMediaTime() + 2;
        while (atomic_load(&entered) != 2) { assert(CACurrentMediaTime() < deadline); pump(handle); }
        [s->window setContentSize:NSMakeSize(320,180)];
        assert(redraw(handle) == 1);
        recover(handle);
        BWWindowMetrics size = bw_window_metrics(handle);
        assert(s->composition.width == (NSUInteger)size.pixel_width && s->composition.height == (NSUInteger)size.pixel_height);
        assert(bw_window_render_stats(handle).drawable_stale > 0);

        uint64_t submitted = bw_window_render_stats(handle).submit.samples;
        [s->window orderOut:nil];
        assert(redraw(handle) == 1);
        assert(bw_window_render_stats(handle).surface_skips > 0);
        assert(bw_window_render_stats(handle).submit.samples == submitted);
        [s->window makeKeyAndOrderFront:nil]; recover(handle);

        settle(s);
        atomic_store(&entered, 0); atomic_store(&fault, 1);
        assert(redraw(handle) == 1);
        deadline = CACurrentMediaTime() + 2;
        while (atomic_load(&entered) != 1) { assert(CACurrentMediaTime() < deadline); pump(handle); }
        source = s->drawables;
        started = CACurrentMediaTime();
        bw_window_close(handle); s = nil;
        double closed = CACurrentMediaTime() - started;
        assert(closed < .1);
        printf("drawable-retry synchronous_ms=%.3f deferred_max_ms=%.3f close_ms=%.3f polls=%u\n",
            blocking * 1000, deferred_max * 1000, closed * 1000, polls);
    }
    BOOL released = NO;
    double deadline = CACurrentMediaTime() + 2;
    while (!released) {
        @autoreleasepool { released = source == nil; }
        assert(CACurrentMediaTime() < deadline); usleep(2000);
    }
    puts("native delayed/nil drawable, recovery, resize, hide/restore and pending-close passed");
}
