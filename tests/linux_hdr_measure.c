#include "../native/linux/gpu.c"
#include "vulkan_pixels.h"

enum { SIDE = 21, MOST = 1100 };
static uint16_t luma[MOST * MOST], chroma[MOST * MOST]; static _Float16 linear[MOST * MOST][4];
static double light_of(double value) { double v = pow(value, 1 / 78.84375); return 100 * pow(fmax(v - .8359375, 0) / (18.8515625 - 18.6875 * v), 1 / .1593017578125); }
static double encoded(double light) { double v = pow(light / 100, .1593017578125); return pow((.8359375 + 18.8515625 * v) / (1 + 18.6875 * v), 78.84375); }

int main(void) {
    static const int large[][2] = {{255, 3}, {5, 258}, {129, 67}, {130, 66}, {131, 65}, {1025, 7}, {1023, 1026}};
    static const float percentiles[] = {100, 90, 50};
    int sizes = (SIDE - 1) * (SIDE - 1), extra = (int)(sizeof large / sizeof *large), bad = 0; uint32_t r = 1;
    double off[3] = {0};
    for (int i = 0; i < MOST * MOST; ++i) chroma[i] = 512;
    for (int k = 0; k < 3; ++k) {
        BWWindow *w = bw_renderer_open(8, 8); if (!w) { fprintf(stderr, "%s\n", bw_window_error()); return 1; }
        BWGpu *g = bw_window_gpu(w); video_Main_ToneParameters tone = {.peak = 1000, .hdr = 1};
        BWRenderPass passes[] = {{.kind = 0, .width = 8, .height = 8}, {.kind = 2, .width = 8, .height = 8}};
        assert(bw_window_quality(w, (BWQualityOptions){.output = 2, .radius = 16, .percentile = percentiles[k]}) == 0);
        assert(bw_window_render_plan(w, passes, 2, NULL, 0) == 0 && bw_window_tone(w, &tone, 1) == 0 && bw_window_hdr_adaptive(w, 1) == 0);
        for (int s = 0; s < sizes + extra; ++s) {
            int width = s < sizes ? 1 + s % (SIDE - 1) : large[s - sizes][0], height = s < sizes ? 1 + s / (SIDE - 1) : large[s - sizes][1], pixels = width * height;
            // Four codes make a bin. The middle ones stay in it after rounding.
            for (int i = 0; i < pixels; ++i) { r = r * 1664525u + 1013904223u; luma[i] = (uint16_t)(4 * ((r >> 12) % 250) + 5); }
            BWVideoFrame f = {.planes = {(uint8_t *)luma, (uint8_t *)chroma, (uint8_t *)chroma}, .strides = {width * 2, width * 2, width * 2}, .display_aspect = 1,
                .color = {.width = width, .height = height, .chroma_width = width, .chroma_height = height, .subsample_x = 1, .subsample_y = 1, .luma_scale = 1.f / 1023,
                    .chroma_scale = 1.f / 1023, .kr = .2627f, .kb = .0593f, .transfer = 16, .primaries = 1, .sample_bytes = 2, .sample_mask = 1023, .chroma_center = 512}};
            bw_window_frame_timing(w, 2.0 * s, 1, 1, 0); assert(bw_window_present(w, &f) == 0 && vkDeviceWaitIdle(g->device) == VK_SUCCESS);
            assert(g->frame->measured); float got[4]; memcpy(got, g->frame->peak.data, sizeof got);
            assert(g->linear_light.width == width && g->linear_light.height == height); read_image(g, &g->linear_light, linear, 8);
            int counts[256] = {0}, rank = (int)ceil((double)pixels * percentiles[k] / 100), bin = 0; double peak = 0, sum = 0;
            for (int i = 0; i < pixels; ++i) {
                double light = .2126 * (double)linear[i][0] + .7152 * (double)linear[i][1] + .0722 * (double)linear[i][2], exact = light_of(luma[i] / 1023.0);
                assert(fabs(light - exact) < 2e-3 * exact + 1e-6); ++counts[(int)floor(luma[i] * 256 / 1023.0)]; peak = fmax(peak, light); sum += light;
            }
            for (int before = counts[0]; before < rank;) before += counts[++bin];
            if (percentiles[k] < 100) peak = fmin(peak, light_of((bin + 1) / 256.0));
            peak = fmax(peak, 1);
            double wrong[3] = {fabs(got[0] / peak - 1), fabs(got[1] - encoded(sum / pixels)), fabs(got[3] - encoded(peak))};
            for (int i = 0; i < 3; ++i) off[i] = fmax(off[i], wrong[i]);
            if (!(wrong[0] < 1e-4 && wrong[1] < 2e-5 && wrong[2] < 2e-5) && ++bad < 9)
                printf("%dx%d at %g%%: peak %.4f, not %.4f; average %.6f, not %.6f; encoded %.6f, not %.6f\n", width, height, (double)percentiles[k], (double)got[0], peak,
                    (double)got[1], encoded(sum / pixels), (double)got[3], encoded(peak));
        }
        bw_window_close(w);
    }
    printf("HDR measuring: %d of %d pictures wrong; peak within %.2g, average within %.2g, encoded peak within %.2g\n", bad, 3 * (sizes + extra), off[0], off[1], off[2]);
    return bad != 0;
}
