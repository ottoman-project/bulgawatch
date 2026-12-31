#ifndef BULGAWATCH_RENDER_PROFILE_H
#define BULGAWATCH_RENDER_PROFILE_H
#include "window.h"
#include <math.h>
#include <string.h>

static inline void profile_invocation(BWRenderPassStats *s, int kind, int axis, int width, int height) {
    if (s->kind != kind || s->axis != axis || s->width != width || s->height != height)
        *s = (BWRenderPassStats){.kind = kind, .axis = axis, .width = width, .height = height};
    ++s->invocations;
}
// Metal's reference CPU timestamps are nanoseconds, GPU counters may use another
// clock. Bracket each submission with paired samples and convert differences.
// Subtract integers before converting to double to retain short spans at uptime.
static inline int profile_accumulate(BWRenderPassStats *s, const uint64_t t[4],
    uint64_t cpu_start, uint64_t gpu_start, uint64_t cpu_end, uint64_t gpu_end) {
    if (cpu_end <= cpu_start || gpu_end <= gpu_start) return 0;
    for (int i = 0; i < 4; ++i)
        if (!t[i] || t[i] == UINT64_MAX || t[i] < gpu_start || t[i] > gpu_end) return 0;
    if (t[1] < t[0] || t[3] < t[2]) return 0;
    const double scale = (double)(cpu_end - cpu_start) / (double)(gpu_end - gpu_start) * 1e-9;
    uint64_t first = t[0] < t[2] ? t[0] : t[2];
    uint64_t last = t[1] > t[3] ? t[1] : t[3];
    const double seconds = (double)(last - first) * scale;
    if (!isfinite(seconds) || seconds < 0) return 0;
    ++s->samples;
    s->gpu_seconds += seconds;
    s->gpu_max_seconds = fmax(s->gpu_max_seconds, seconds);
    s->vertex_seconds += (double)(t[1] - t[0]) * scale;
    s->fragment_seconds += (double)(t[3] - t[2]) * scale;
    return 1;
}
#endif
