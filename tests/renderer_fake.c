#include "render_profile.h"
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

struct BWWindow {
    int lut;
    int width, height, plan_count, configured, deband, dither, profiling, has_frame;
    int source_width, source_height, chroma_width, chroma_height, color_dirty, luma_cached;
    BWRenderPass plan[32];
    BWRenderStats stats;
    BWRenderPassStats passes[BW_RENDER_PROFILE_SLOTS];
    video_Main_ToneParameters tone;
    int peak_source, adaptive, measure;
};
BWWindow *bw_renderer_open(int32_t width, int32_t height) {
    assert(width > 0 && height > 0);
    BWWindow *s = calloc(1, sizeof *s);
    assert(s);
    s->width = width; s->height = height;
    puts("renderer-test-double: no GPU timings or allocations");
    return s;
}
void bw_window_close(BWWindow *s) { free(s); }
const char *bw_window_error(void) { return "renderer test double error"; }
BWExtent bw_window_extent(BWWindow *s, double aspect) {
    assert(fabs(aspect - (double)s->width / s->height) < 1e-6);
    return (BWExtent){s->width, s->height};
}
int32_t bw_window_render_plan(BWWindow *s, const BWRenderPass *p, int32_t count,
    const float *weights, int32_t weight_count) {
    assert(count >= 0 && count <= 32);
    assert(count ? p != NULL : p == NULL);
    assert(weight_count >= 0 && (weight_count ? weights != NULL : weights == NULL));
    for (int i = 0; i < count; ++i) {
        assert((p[i].kind >= 0 && p[i].kind <= 2) || p[i].kind == 6);
        assert(p[i].width > 0 && p[i].height > 0 && bw_weights_fit(&p[i], weight_count));
        s->plan[i] = p[i];
    }
    if (count) assert(p[count - 1].width == s->width && p[count - 1].height == s->height);
    s->plan_count = count; s->configured = 1;
    return 0;
}
int32_t bw_window_tone(BWWindow *s, const video_Main_ToneParameters *p, int32_t source) {
    s->tone = *p; s->peak_source = source; return 0;
}
int32_t bw_window_deband(BWWindow *s, int32_t enabled) {
    assert(enabled == 0 || enabled == 1);
    if (s->deband != enabled) s->color_dirty = 1;
    s->deband = enabled; return 0;
}
int32_t bw_window_dither(BWWindow *s, int32_t mode) { assert(mode >= 0 && mode <= 2); s->dither = mode; return 0; }
int32_t bw_window_profile(BWWindow *s, int32_t enabled) {
    assert(enabled == 0 || enabled == 1);
    s->profiling = enabled; memset(s->passes, 0, sizeof s->passes); return 0;
}
const char *bw_window_profile_reason(BWWindow *s) { (void)s; return "test double: counters unavailable"; }
BWRenderPassStats bw_window_pass_stats(BWWindow *s, int32_t slot) {
    assert(slot >= 0 && slot < BW_RENDER_PROFILE_SLOTS); return s->passes[slot];
}
void bw_window_reset_render_stats(BWWindow *s) {
    s->stats = (BWRenderStats){0}; memset(s->passes, 0, sizeof s->passes);
}
BWRenderStats bw_window_render_stats(BWWindow *s) {
    BWRenderStats stats = s->stats;
    stats.hdr = s->tone.hdr; stats.source_peak = s->tone.hdr ? s->tone.peak : 0;
    stats.peak_source = s->peak_source; return stats;
}
static void pass(BWWindow *s, int slot, int kind, int axis, int width, int height) {
    ++s->stats.passes;
    if (slot < 36 || slot >= 38) ++s->stats.video_passes;
    if (s->profiling) profile_invocation(&s->passes[slot], kind, axis, width, height);
}
int32_t bw_window_redraw(BWWindow *s) {
    assert(s->has_frame);
    if (s->color_dirty) {
        if (s->deband && !s->luma_cached) {
            pass(s, 38, BW_PASS_UNPACK_Y, 0, s->source_width, s->source_height);
            s->luma_cached = 1;
        }
        if (s->deband) {
            pass(s, 1, BW_PASS_DEBAND_CB, 0, s->chroma_width, s->chroma_height);
            pass(s, 2, BW_PASS_DEBAND_CR, 0, s->chroma_width, s->chroma_height);
            pass(s, 0, BW_PASS_DEBAND_COLOR, 0, s->source_width, s->source_height);
        } else {
            pass(s, 3, BW_PASS_COLOR, 0, s->source_width, s->source_height);
        }
        if (s->measure && s->adaptive && s->tone.hdr) {
            int width=s->source_width, height=s->source_height, level=0;
            do {
                width=(width+3)/4; height=(height+3)/4;
                int slot=(level<4 ? 49 : 50)+level;
                pass(s, slot, level==0 ? BW_PASS_HDR_MEASURE : BW_PASS_HDR_REDUCE, 0, width, height); ++level;
            } while (width>1 || height>1);
            pass(s,53,BW_PASS_HDR_ADAPT,0,1,1);
        }
        s->measure=0;
        for (int i = 0; i < s->plan_count; ++i) {
            BWRenderPass p = s->plan[i];
            pass(s, 4 + i, p.kind == 0 ? BW_PASS_BILINEAR : p.kind == 2 ? BW_PASS_TONE : BW_PASS_FILTER,
                p.axis, p.width, p.height);
        }
        if (s->lut) {
            BWRenderPass last=s->plan_count ? s->plan[s->plan_count-1] : (BWRenderPass){.width=s->source_width,.height=s->source_height};
            pass(s,57,BW_PASS_LUT,0,last.width,last.height);
        }
        s->color_dirty = 0;
    }
    pass(s, 37, BW_PASS_OUTPUT_NONE + s->dither, 0, s->width, s->height);
    return 0;
}
int32_t bw_window_present(BWWindow *s, const BWVideoFrame *frame) {
    assert(s->configured && frame && frame->planes[0] && frame->planes[1] && frame->planes[2]);
    int w = (int)frame->color.width, h = (int)frame->color.height;
    if (!s->plan_count) assert(w == s->width && h == s->height);
    if (!s->has_frame) {
        float antiring = 0;
        for (int i = 0; i < s->plan_count; ++i) antiring = fmaxf(antiring, s->plan[i].antiring);
        printf("test-settings deband=%d dither=%d hdr=%u compress=%u transfer=%u primaries=%u antiring=%.1f\n",
            s->deband, s->dither, s->tone.hdr, s->tone.compress, frame->color.transfer, frame->color.primaries, antiring);
    }
    s->has_frame = 1;
    s->source_width = w; s->source_height = h;
    s->chroma_width = (int)frame->color.chroma_width; s->chroma_height = (int)frame->color.chroma_height;
    s->color_dirty = 1; s->measure = 1;
    s->luma_cached = s->deband;
    for (int i = s->deband ? 0 : 1; i < 3; ++i)
        pass(s, 38 + i, BW_PASS_UNPACK_Y + i, 0, i ? (int)frame->color.chroma_width : w, i ? (int)frame->color.chroma_height : h);
    return bw_window_redraw(s);
}

int32_t bw_window_hdr_adaptive(BWWindow *s, int32_t enabled) { assert(enabled == 0 || enabled == 1); s->adaptive=enabled; return 0; }

void bw_window_frame_timing(BWWindow *s, double pts, int64_t generation, double speed, int32_t paused) { (void)s; (void)pts; (void)generation; (void)speed; (void)paused; }

int32_t bw_window_lut(BWWindow *s, const float *rgba, int32_t size, video_Main_LutParameters p) {
    assert(s && rgba && size>=2 && size<=65 && p.strength==1 && p.linear==0); s->lut=1; return 0;
}
