#include "../native/linux/gpu.c"
#include "vulkan_pixels.h"

enum { W = 49, H = 37, CW = 25, CH = 19 };
static uint8_t planes[3][W * H * 2], expected[W * H * 8], direct[W * H * 8];

static BWVideoFrame picture(int deep, uint32_t seed) {
    uint32_t r = seed, most = deep ? 1023 : 255, size = deep ? 2 : 1; float unit = deep ? 4 : 1;
    for (int p = 0; p < 3; ++p) for (int i = 0; i < (p ? CW * CH : W * H); ++i) {
        r = r * 1664525u + 1013904223u; uint16_t value = (uint16_t)(r >> 12 & most);
        if (deep) memcpy(planes[p] + 2 * i, &value, 2); else planes[p][i] = (uint8_t)value;
    }
    return (BWVideoFrame){.planes = {planes[0], planes[1], planes[2]}, .strides = {W * (int)size, CW * (int)size, CW * (int)size}, .display_aspect = 1,
        .color = {.width = W, .height = H, .chroma_width = CW, .chroma_height = CH, .subsample_x = 2, .subsample_y = 2, .chroma_origin_y = .5f,
            .luma_offset = 16 * unit, .luma_scale = 1 / (219 * unit), .chroma_scale = 1 / (224 * unit), .kr = .2126f, .kb = .0722f,
            .transfer = 1, .primaries = 1, .sample_bytes = size, .sample_mask = most, .chroma_center = 128 * unit}};
}
static void fill(BWSharedPicture *to, int deep) {
    size_t size = deep ? 2 : 1; to->pairs = (W * H * size + 255) & ~(size_t)255;
    for (int p = 0; p < 3; ++p) for (int i = 0; i < (p ? CW * CH : W * H); ++i) {
        size_t at = p ? to->pairs + (size_t)(2 * i + p - 1) * size : (size_t)i * size;
        if (deep) { uint16_t v; memcpy(&v, planes[p] + 2 * i, 2); v = (uint16_t)(v << 6); memcpy(to->data + at, &v, 2); } else to->data[at] = planes[p][i];
    }
}
static BWVideoFrame shared_frame(BWVideoFrame f, BWSharedPicture *p) {
    memset(f.planes, 0, sizeof f.planes); memset(f.strides, 0, sizeof f.strides);
    f.surface = p; if (f.color.sample_bytes == 2) f.color.big_endian = 2;
    return f;
}
int main(void) {
    BWWindow *w = bw_renderer_open(W, H); assert(w && bw_window_takes_surfaces(w));
    BWGpu *g = bw_window_gpu(w); PFN_vkGetMemoryHostPointerPropertiesEXT describe = g->describe_host;
    BWQualityOptions q = {.strength = 3, .radius = 16, .grain = 2, .cubic = 1, .output = 1, .percentile = 100};
    assert(bw_window_quality(w, q) == 0 && bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
    BWSharedPicture *pool[2]; for (int i = 0; i < 2; ++i) assert((pool[i] = bw_shared_create(W * H * 4)));
    for (int i = 0; i < 32; ++i) {
        int deep = i & 1; g->describe_host = i < 24 ? describe : NULL;
        if (i == 24) bw_window_invalidate(w, 1);
        BWSharedPicture *to = atomic_load(&pool[0]->users) ? pool[1] : pool[0]; assert(!atomic_load(&to->users));
        BWVideoFrame f = picture(deep, (uint32_t)i + 1); assert(bw_window_deband(w, i >> 1 & 1) == 0);
        assert(bw_window_present(w, &f) == 0); read_pixels(w, expected, 8);
        bw_shared_use(to); fill(to, deep);
        BWVideoFrame s = shared_frame(f, to);
        assert(bw_window_present(w, &s) == 0); read_pixels(w, direct, 8); assert(!memcmp(direct, expected, sizeof expected));
        bw_shared_release(to); assert(i >= 24 || !describe || atomic_load(&to->users) == 1);
        assert(bw_window_redraw(w) == 0); read_pixels(w, direct, 8); assert(!memcmp(direct, expected, sizeof expected));
    }
    BWVideoFrame f = picture(0, 99);
    for (int i = 0; i < 2; ++i) { atomic_store(&pool[i]->retired, 1); assert(bw_window_present(w, &f) == 0); }
    for (int i = 0; i < 2; ++i) { assert(!atomic_load(&pool[i]->users) && atomic_load(&pool[i]->owners) == 1); bw_shared_disown(pool[i]); }
    f.surface = bw_shared_create(16); assert(f.surface && bw_window_present(w, &f) < 0); bw_shared_disown(f.surface);
    printf("%s: pictures in shared memory match pictures in planes%s\n", bw_gpu_name(g), describe ? "" : " (copied)");
    bw_window_close(w);
}
