#import <Foundation/Foundation.h>
#include "window.h"
#include <math.h>
#include <assert.h>
#include "display_feedback.h"
static void equal(double a, double b) { assert(fabs(a-b) < 1e-9); }
int main(void) { @autoreleasepool {
    BWDisplayFeedback *f = [BWDisplayFeedback new];
    assert([f reserve] == 0);
    [f enable:YES];
    BWPresentation tag = {.kind=BW_PRESENT_VIDEO,.speed=1};
    uint64_t ticket = [f reserve];
    [f record:1 requested:.99 gpuEnd:.98 tag:tag epoch:ticket];
    tag.pts = .04;
    [f record:1.04 requested:1.03 gpuEnd:1.02 tag:tag epoch:[f reserve]];
    BWDisplayStats s = [f snapshot];
    assert(s.requests == 2 && s.presented == 2 && s.video_presented == 2 && s.interval.samples == 1);
    equal(s.latency.seconds,.02); equal(s.gpu_latency.seconds,.04); equal(s.interval.seconds,.04); equal(s.jitter.seconds,0);
    tag.pts = .08;
    [f record:1.02 requested:1 gpuEnd:.99 tag:tag epoch:[f reserve]];
    assert([f snapshot].reordered == 1 && [f snapshot].interval.samples == 1);
    // Already requested old pictures can be reported after a seek/resize; they
    // contribute latency but cannot seed current-generation frame pacing.
    ticket = [f reserve]; [f invalidate];
    [f record:1.08 requested:1.07 gpuEnd:1.06 tag:tag epoch:ticket];
    tag.generation = 1; tag.pts = 5;
    [f record:2 requested:1.99 gpuEnd:1.98 tag:tag epoch:[f reserve]];
    assert([f snapshot].stale == 1 && [f snapshot].interval.samples == 1);
    tag.pts = 5.04;
    [f record:2.06 requested:2.05 gpuEnd:2.04 tag:tag epoch:[f reserve]];
    s = [f snapshot]; assert(s.jitter_over_8ms == 1); equal(s.jitter.max_seconds,.02);
    uint64_t old = [f reserve]; [f invalidate];
    tag.pts = 6;
    [f record:3 requested:2.99 gpuEnd:2.98 tag:tag epoch:[f reserve]];
    [f record:0 requested:2 gpuEnd:1.9 tag:tag epoch:old];
    tag.pts = 6.04;
    [f record:3.04 requested:3.03 gpuEnd:3.02 tag:tag epoch:[f reserve]];
    assert([f snapshot].interval.samples == 3);
    tag.speed = 2; tag.pts = 6.08;
    [f record:3.08 requested:3.07 gpuEnd:3.06 tag:tag epoch:[f reserve]];
    assert([f snapshot].interval.samples == 3);
    [f record:0 requested:3 gpuEnd:2.9 tag:tag epoch:[f reserve]];
    [f record:NAN requested:3 gpuEnd:2.9 tag:tag epoch:[f reserve]];
    [f record:2 requested:3 gpuEnd:2.9 tag:tag epoch:[f reserve]];
    s = [f snapshot]; assert(s.skipped == 2 && s.invalid == 2 && s.pending == 0);
    uint64_t tickets[8]; for (int i=0;i<8;++i) tickets[i] = [f reserve];
    assert([f reserve] == 0 && [f snapshot].untracked == 1);
    const uint64_t *values = tickets;
    dispatch_apply(8, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^(size_t i) {
        [f record:0 requested:3 gpuEnd:2.9 tag:tag epoch:values[i]];
    });
    s = [f snapshot]; assert(s.pending == 0);
    assert(s.requests == s.presented + s.skipped + s.invalid + s.untracked);
    [f close]; assert([f reserve] == 0);
    [f record:4 requested:3 gpuEnd:2.9 tag:tag epoch:ticket];
    assert([f snapshot].requests == s.requests);
    puts("PASS display timestamps, skips, stale/reordered callbacks, cadence, bounds, concurrency and close");
} }
