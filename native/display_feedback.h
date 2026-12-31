// Callback-owned statistics only: never retains a window, drawable or renderer.
// Eight outstanding callbacks bound retained bookkeeping if feedback stops.
// Times here are Core Animation host/uptime; only differences cross into Yugo.
@interface BWDisplayFeedback : NSObject {
    BWDisplayStats stats;
    uint64_t epoch;
    BOOL stopped, anchor;
    double previous_time, previous_pts, previous_speed;
    int64_t previous_generation;
}
- (void)enable:(BOOL)enabled;
- (uint64_t)reserve;
- (void)record:(double)time requested:(double)requested gpuEnd:(double)gpu_end tag:(BWPresentation)tag epoch:(uint64_t)ticket;
- (void)invalidate;
- (void)close;
- (BWDisplayStats)snapshot;
@end
@implementation BWDisplayFeedback
- (instancetype)init { if ((self = [super init])) epoch = 1; return self; }
- (void)enable:(BOOL)enabled { @synchronized(self) { stats.enabled = enabled; anchor = NO; } }
- (uint64_t)reserve {
    @synchronized(self) {
        if (stopped || !stats.enabled) return 0;
        ++stats.requests;
        if (stats.pending == 8) { ++stats.untracked; return 0; }
        ++stats.pending; return epoch;
    }
}
static void display_sample(BWStageTiming *timing, double seconds) {
    ++timing->samples; timing->seconds += seconds;
    timing->max_seconds = fmax(timing->max_seconds, seconds);
}
- (void)record:(double)time requested:(double)requested gpuEnd:(double)gpu_end tag:(BWPresentation)tag epoch:(uint64_t)ticket {
    @synchronized(self) {
        if (stopped) return;
        --stats.pending;
        if (ticket != epoch) ++stats.stale;
        if (time == 0) { ++stats.skipped; if (ticket == epoch) anchor = NO; return; }
        if (!isfinite(time) || !isfinite(requested) || time < requested) {
            ++stats.invalid; if (ticket == epoch) anchor = NO; return;
        }
        ++stats.presented;
        display_sample(&stats.latency, time - requested);
        if (isfinite(gpu_end) && gpu_end > 0 && time >= gpu_end)
            display_sample(&stats.gpu_latency, time - gpu_end);
        if (tag.kind != BW_PRESENT_VIDEO) return;
        ++stats.video_presented;
        if (ticket != epoch) return;
        if (tag.paused || !isfinite(tag.pts) || !isfinite(tag.speed) || tag.speed <= 0) { anchor = NO; return; }
        if (anchor && time <= previous_time) { ++stats.reordered; return; }
        if (anchor && tag.generation == previous_generation && tag.speed == previous_speed && tag.pts > previous_pts) {
            double interval = time - previous_time;
            double jitter = fabs(interval - (tag.pts - previous_pts) / tag.speed);
            display_sample(&stats.interval, interval); display_sample(&stats.jitter, jitter);
            if (jitter > .008) ++stats.jitter_over_8ms;
        }
        anchor = YES; previous_time = time; previous_pts = tag.pts;
        previous_speed = tag.speed; previous_generation = tag.generation;
    }
}
- (void)invalidate { @synchronized(self) { ++epoch; anchor = NO; } }
- (void)close { @synchronized(self) { stopped = YES; ++epoch; anchor = NO; } }
- (BWDisplayStats)snapshot { @synchronized(self) { return stats; } }
@end
