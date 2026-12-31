#include "../native/linux/gpu.c"
#include "vulkan_pixels.h"

enum { W = 67, H = 41, CW = 34, CH = 21 };
typedef struct { const char *name; int bits, bytes, order, pairs; } Kind;
static const Kind kinds[] = {{"8 bits", 8, 1, 0, 0}, {"10 bits", 10, 2, 0, 0}, {"10 bits, swapped", 10, 2, 1, 0}, {"16 bits", 16, 2, 0, 0},
    {"8 bits in pairs", 8, 1, 0, 1}, {"10 upper bits in pairs", 10, 2, 2, 1}};
static uint32_t seed = 1;
static uint32_t any(void) { seed = seed * 1664525u + 1013904223u; return seed >> 8; }
static uint32_t hash(uint32_t v) { uint32_t x = v ^ 0x9e3779b9; x ^= x << 13; x ^= x >> 17; return x ^ x << 5; }

static double at(const uint16_t *p, int w, int h, int x, int y, int most) { return (double)p[(y < 0 ? 0 : y >= h ? h - 1 : y) * w + (x < 0 ? 0 : x >= w ? w - 1 : x)] / most; }
static double exact(const uint16_t *p, int w, int h, int x, int y, int most, uint32_t plane, const BWQualityOptions *q, int rounds) {
    double value = at(p, w, h, x, y, most); uint32_t key = (uint32_t)x ^ (uint32_t)y << 16 ^ (plane + 1);
    for (int i = 1; i <= rounds; ++i) {
        int radius = q->radius * (rounds == 1 ? 2 : i); uint32_t z = hash(key ^ (uint32_t)i << 24); double limit = q->strength / 1000 / i;
        int dx = (int)((z & 65535) % (uint32_t)(radius + 1)), dy = (int)((z >> 16) % (uint32_t)(radius + 1)); while (dx * dx + dy * dy > radius * radius) --dy;
        const double near[] = {at(p, w, h, x + dx, y + dy, most), at(p, w, h, x - dx, y - dy, most), at(p, w, h, x - dy, y + dx, most), at(p, w, h, x + dy, y - dx, most)};
        double mean = (near[0] + near[1] + near[2] + near[3]) / 4; int keep = !(fabs(mean - value) < limit);
        for (int k = 0; k < 4; ++k) keep |= !(fabs(near[k] - value) < 4 * limit);
        if (!keep) value = mean;
    }
    if (q->grain != 0) value = fmin(1, fmax(0, value + ((hash(hash(key ^ 0xa17c3721)) & 65535) / 32767.5 - 1) * q->grain / 1000));
    return value;
}

int main(void) {
    static uint16_t codes[3][W * H]; static uint8_t planes[3][W * H * 2]; static float got[W * H]; static _Float16 linear[W * H][4];
    const int widths[] = {W, CW, CW}, heights[] = {H, CH, CH}; double off = 0, light = 0; int changed = 0, pictures = 0;
    for (int run = 0; run < 4 * (int)COUNT(kinds); ++run) {
        const Kind *k = &kinds[run / 4]; int copies = run & 1, rounds = 1 + (run >> 1 & 1), most = (1 << k->bits) - 1;
        const BWQualityOptions q = {.strength = 40, .radius = 3 + 5 * (run % 3), .grain = run % 5 ? 0 : 2, .output = 1, .percentile = 100};
        BWWindow *w = bw_renderer_open(W, H); if (!w) { fprintf(stderr, "%s\n", bw_window_error()); return 1; }
        BWGpu *g = bw_window_gpu(w); int able = g->copies; g->copies = able && copies; g->integrated = rounds == 1;
        assert(bw_window_quality(w, q) == 0 && bw_window_deband(w, 1) == 0 && bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
        BWSharedPicture *shared = bw_shared_create(W * H * 4); assert(shared); shared->pairs = (W * H * (size_t)k->bytes + 255) & ~(size_t)255;
        for (int p = 0; p < 3; ++p) for (int i = 0; i < widths[p] * heights[p]; ++i) {
            int x = i % widths[p]; double value = .4 + .001 * x + .06 * (any() % 1000 / 1000.) + (x > 40 ? .3 : 0); codes[p][i] = (uint16_t)(value * most);
            uint32_t v = codes[p][i]; uint8_t bytes[2];
            if (k->order == 1) v = v >> 8 | (v & 255) << 8;
            if (k->order == 2) v = v << 6 | (any() & 63);
            bytes[0] = (uint8_t)v; bytes[1] = (uint8_t)(v >> 8);
            uint8_t *to = !k->pairs ? planes[p] + i * k->bytes : shared->data + (p ? shared->pairs + (size_t)(2 * i + p - 1) * (size_t)k->bytes : (size_t)i * (size_t)k->bytes);
            memcpy(to, bytes, (size_t)k->bytes);
        }
        BWVideoFrame f = {.planes = {planes[0], planes[1], planes[2]}, .strides = {W * k->bytes, CW * k->bytes, CW * k->bytes}, .display_aspect = 1,
            .color = {.width = W, .height = H, .chroma_width = CW, .chroma_height = CH, .subsample_x = 2, .subsample_y = 2, .luma_scale = 1.f / (float)most, .kr = .2126f, .kb = .0722f,
                .transfer = 8, .primaries = 1, .sample_bytes = (uint32_t)k->bytes, .sample_mask = (uint32_t)most, .big_endian = (uint32_t)k->order}};
        if (k->pairs) { memset(f.planes, 0, sizeof f.planes); memset(f.strides, 0, sizeof f.strides); f.surface = shared; }
        assert(bw_window_present(w, &f) == 0);
        assert((g->unpacked[0].format != VK_FORMAT_R32_SFLOAT) == (able && copies && k->order != 1));
        for (int turn = 0; turn < 2; ++turn) {
            for (int p = 1; p < 3; ++p) {
                read_image(g, &g->debanded[p], got, 4);
                for (int i = 0; i < CW * CH; ++i) {
                    double want = exact(codes[p], CW, CH, i % CW, i / CW, most, (uint32_t)p, &q, rounds), wrong = fabs((double)got[i] - want);
                    changed += fabs(want - (double)codes[p][i] / most) > 1e-6; off = fmax(off, wrong);
                    if (!(wrong < 1e-6)) { printf("%s, %s, %d rounds: plane %d at %d,%d is %.7f, not %.7f\n", k->name, copies ? "copied" : "drawn", rounds, p, i % CW, i / CW, (double)got[i], want); return 1; }
                }
            }
            read_image(g, &g->linear_light, linear, 8);
            for (int i = 0; i < W * H; ++i) {
                double want = exact(codes[0], W, H, i % W, i / W, most, 0, &q, rounds), wrong = fabs((double)linear[i][1] - want); light = fmax(light, wrong);
                if (!(wrong < 6e-4)) { printf("%s, %s, %d rounds: luma at %d,%d is %.5f, not %.5f\n", k->name, copies ? "copied" : "drawn", rounds, i % W, i / W, (double)linear[i][1], want); return 1; }
            }
            ++pictures; if (turn) break;
            assert(bw_window_deband(w, 0) == 0 && bw_window_redraw(w) == 0);
            for (int p = 1; p < 3; ++p) {
                assert(g->unpacked[p].format == VK_FORMAT_R32_SFLOAT); read_image(g, &g->unpacked[p], got, 4);
                for (int i = 0; i < CW * CH; ++i) assert(got[i] == (float)codes[p][i]);
            }
            read_image(g, &g->linear_light, linear, 8);
            for (int i = 0; i < W * H; ++i) assert(fabs((double)linear[i][1] - (double)codes[0][i] / most) < 6e-4);
            assert(bw_window_deband(w, 1) == 0 && bw_window_redraw(w) == 0);
        }
        bw_window_close(w); bw_shared_disown(shared);
    }
    assert(changed > pictures * CW * CH / 2);
    printf("debanding: %d pictures agree with the CPU, chroma within %.2g and light within %.2g\n", pictures, off, light);
    return 0;
}
