#include "render_profile.h"
#include <assert.h>
#include <stdio.h>

static void close_to(double actual, double expected) {
    assert(fabs(actual - expected) < 1e-15);
}
int main(void) {
    BWRenderPassStats s = {0};
    profile_invocation(&s, BW_PASS_COLOR, 0, 3840, 2160);
    const uint64_t t[] = {120, 160, 140, 220};
    assert(profile_accumulate(&s, t, 1000, 100, 2000, 300));
    assert(s.samples == 1 && s.invocations == 1);
    close_to(s.gpu_seconds, 500e-9);
    close_to(s.vertex_seconds, 200e-9);
    close_to(s.fragment_seconds, 400e-9);
    uint64_t base = UINT64_C(1) << 60;
    const uint64_t late[] = {base + 10, base + 11, base + 10, base + 13};
    profile_invocation(&s, BW_PASS_COLOR, 0, 3840, 2160);
    assert(profile_accumulate(&s, late, base, base, base + 100, base + 100));
    close_to(s.gpu_seconds, 503e-9);
    close_to(s.gpu_max_seconds, 500e-9);
    assert(s.samples == 2 && s.invocations == 2);
    const uint64_t invalid[][4] = {
        {0, 160, 140, 220}, {120, UINT64_MAX, 140, 220},
        {99, 160, 140, 220}, {120, 160, 140, 301},
        {160, 120, 140, 220}, {120, 160, 220, 140},
    };
    BWRenderPassStats saved = s;
    for (unsigned i = 0; i < sizeof invalid / sizeof *invalid; ++i)
        assert(!profile_accumulate(&s, invalid[i], 1000, 100, 2000, 300));
    assert(!profile_accumulate(&s, t, 1000, 100, 1000, 300));
    assert(!profile_accumulate(&s, t, 2000, 100, 1000, 300));
    assert(!profile_accumulate(&s, t, 1000, 100, 2000, 100));
    assert(!profile_accumulate(&s, t, 1000, 300, 2000, 100));
    assert(!memcmp(&s, &saved, sizeof s));
    // Equal counters are valid; unavailable counters are not zero-duration samples.
    const uint64_t equal[] = {150, 150, 150, 150};
    assert(profile_accumulate(&s, equal, 1000, 100, 2000, 300));
    assert(s.samples == 3);
    close_to(s.gpu_seconds, 503e-9);
    profile_invocation(&s, BW_PASS_FILTER, 1, 960, 540);
    assert(s.kind == BW_PASS_FILTER && s.axis == 1 && s.width == 960 && s.height == 540);
    assert(s.invocations == 1 && !s.samples && !s.gpu_seconds && !s.gpu_max_seconds);
    profile_invocation(&s, BW_PASS_FILTER, 1, 960, 1080);
    assert(s.invocations == 1 && s.height == 1080);
    puts("Render timestamp calibration, missing samples and slot identity passed");
}
