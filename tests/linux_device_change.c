#include "../native/linux/gpu.c"
#include "vulkan_pixels.h"

enum { W = 48, H = 32 };
static uint8_t planes[3][W * H], old[W * H * 4 * 2], new[W * H * 4 * 2], plain[W * H * 4 * 2];

int main(void) {
    uint32_t r = 7;
    for (int p = 0; p < 3; ++p) for (int i = 0; i < W * H; ++i) { r = r * 1664525u + 1013904223u; planes[p][i] = (uint8_t)((p ? 96 : 40 + i % W * 3) + (r >> 20 & 31)); }
    BWVideoFrame f = {.planes = {planes[0], planes[1], planes[2]}, .strides = {W, W / 2, W / 2}, .display_aspect = 1,
        .color = {.width = W, .height = H, .chroma_width = W / 2, .chroma_height = H / 2, .subsample_x = 2, .subsample_y = 2, .chroma_origin_y = .5f,
            .luma_offset = 16, .luma_scale = 1 / 219.f, .chroma_scale = 1 / 224.f, .kr = .2627f, .kb = .0593f, .transfer = 16, .primaries = 9,
            .sample_bytes = 1, .sample_mask = 255, .chroma_center = 128}};
    BWWindow *a = bw_renderer_open(2 * W, H / 2), *b = bw_renderer_open(2 * W, H / 2); assert(a && b);
    f.display_aspect = 2. * W / (H / 2.);
    BWGpu *from = bw_window_gpu(a), *to = bw_window_gpu(b);
    BWQualityOptions q = {.strength = 20, .radius = 9, .grain = 4, .cubic = 1, .percentile = 99};
    float weights[12]; for (int i = 0; i < 12; ++i) weights[i] = (float)(cos(i * .5) / 6);
    BWRenderPass passes[] = {{.kind = 6, .axis = 0, .width = 2 * W, .height = H, .antiring = .7f}, {.kind = 6, .axis = 1, .width = 2 * W, .height = H / 2}, {.kind = 2, .width = 2 * W, .height = H / 2}};
    float lut[8 * 4]; for (int i = 0; i < 8; ++i) { lut[4 * i] = i & 1 ? .8f : .1f; lut[4 * i + 1] = i & 2 ? 1 : .2f; lut[4 * i + 2] = i & 4 ? .6f : 0; lut[4 * i + 3] = 1; }
    video_Main_LutParameters table = {.strength = .5f, .red_scale = 1, .green_scale = 1, .blue_scale = 1};
    video_Main_ToneParameters tone = {.peak = 1200, .hdr = 1, .curve = 1};
    assert(bw_window_render_plan(b, NULL, 0, NULL, 0) == 0 && bw_window_present(b, &f) == 0); read_pixels(b, plain, 4); bw_window_close(b);
    b = bw_renderer_open(2 * W, H / 2); assert(b); to = bw_window_gpu(b);
    assert(bw_window_quality(a, q) == 0 && bw_window_deband(a, 1) == 0 && bw_window_dither(a, 2) == 0 && bw_window_tone(a, &tone, 2) == 0 && bw_window_frame_limit(a, 1) == 0 &&
        bw_window_render_plan(a, passes, 3, weights, 12) == 0 && bw_window_lut(a, lut, 2, table) == 0);
    for (int i = 0; i < 3; ++i) assert(bw_window_present(a, &f) == 0);
    assert(bw_window_lut_settings(a, 1, .8f) == 0 && bw_window_present(a, &f) == 0); read_pixels(a, old, 4);
    assert(bw_gpu_adopt(to, from, lut) == 0 && to->stats.completed == 4 && to->frame_limit == 1);
    bw_window_close(a);
    assert(bw_window_present(b, &f) == 0); read_pixels(b, new, 4);
    assert(!memcmp(old, new, 2 * W * (H / 2) * 4) && memcmp(old, plain, 2 * W * (H / 2) * 4));
    a = bw_renderer_open(2 * W, H / 2); assert(a && bw_window_lut_settings(b, 0, .8f) == 0);
    assert(bw_gpu_adopt(bw_window_gpu(a), to, lut) == 0 && bw_window_lut_settings(a, 1, .8f) == 0 && bw_window_present(a, &f) == 0); read_pixels(a, new, 4);
    assert(!memcmp(old, new, 2 * W * (H / 2) * 4));
    assert(bw_gpu_adopt(bw_window_gpu(a), to, lut) < 0);
    printf("%s: a new device takes over all settings\n", bw_gpu_name(to));
    bw_window_close(a); bw_window_close(b);
}
