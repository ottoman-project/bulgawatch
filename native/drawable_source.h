// One asynchronous drawable request and at most one ready drawable. AppKit and
// rendering remain on the controlling thread; only nextDrawable runs here.
// CAMetalLayer may wait a second before returning nil. Never hold this lock
// across that wait, and never retain BWWindowState from the worker.
@interface BWDrawableSource : NSObject {
    dispatch_queue_t queue;
    id<CAMetalDrawable> ready;
    BOOL pending, stopped;
    uint64_t generation, stats_generation, misses, stale;
    BWStageTiming timing;
}
- (void)request:(CAMetalLayer *)layer;
- (id<CAMetalDrawable>)take:(CGSize)size;
- (void)invalidate;
- (void)close;
- (void)resetStats;
- (void)copyStats:(BWRenderStats *)stats;
@end
@implementation BWDrawableSource
- (instancetype)init {
    if ((self = [super init])) queue = dispatch_queue_create("org.bulgawatch.drawable", DISPATCH_QUEUE_SERIAL);
    return self;
}
- (void)request:(CAMetalLayer *)layer {
    @synchronized (self) {
        if (stopped || pending || ready) return;
        pending = YES;
        uint64_t epoch = generation, stats_epoch = stats_generation;
        dispatch_async(queue, ^{
            @autoreleasepool {
                double started = CACurrentMediaTime();
                id<CAMetalDrawable> drawable = [layer nextDrawable];
                double elapsed = CACurrentMediaTime() - started;
                @synchronized (self) {
                    if (stats_epoch == self->stats_generation) {
                        ++self->timing.samples; self->timing.seconds += elapsed;
                        self->timing.max_seconds = fmax(self->timing.max_seconds, elapsed);
                        if (!drawable) ++self->misses;
                        else if (self->stopped || epoch != self->generation) ++self->stale;
                    }
                    if (!self->stopped && epoch == self->generation) self->ready = drawable;
                    self->pending = NO;
                }
            }
        });
    }
}
- (id<CAMetalDrawable>)take:(CGSize)size {
    @synchronized (self) {
        id<CAMetalDrawable> result = ready; ready = nil;
        if (result && (result.texture.width != (NSUInteger)size.width || result.texture.height != (NSUInteger)size.height)) {
            ++stale; return nil;
        }
        return result;
    }
}
- (void)invalidate {
    @synchronized (self) { ++generation; if (ready) ++stale; ready = nil; }
}
- (void)close {
    @synchronized (self) { stopped = YES; ++generation; ready = nil; }
}
- (void)resetStats {
    @synchronized (self) { ++stats_generation; timing = (BWStageTiming){0}; misses = stale = 0; }
}
- (void)copyStats:(BWRenderStats *)stats {
    @synchronized (self) {
        stats->drawable = timing; stats->drawable_misses = misses;
        stats->drawable_stale = stale; stats->drawable_pending = pending;
    }
}
@end
