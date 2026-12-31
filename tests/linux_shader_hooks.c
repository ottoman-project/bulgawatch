#include "../native/linux/gpu.c"
#include "vulkan_pixels.h"
#include <unistd.h>

static uint8_t luma[64], chroma[64];
static const BWVideoFrame frame = {.planes = {luma, chroma, chroma}, .strides = {8, 8, 8}, .display_aspect = 1,
    .color = {.width = 8, .height = 8, .chroma_width = 8, .chroma_height = 8, .sample_bytes = 1, .sample_mask = 255, .subsample_x = 1, .subsample_y = 1,
        .luma_scale = 1.0f / 255, .chroma_scale = 1.0f / 255, .chroma_center = 128, .kr = .2126f, .kb = .0722f, .transfer = 8, .primaries = 1}};
static uint8_t pixels[8 * 8 * 4];
static void good(int32_t result) { if (result < 0) { fprintf(stderr, "%s\n", bw_window_error()); abort(); } }
static BWWindow *open_test(void) {
    BWWindow *w = bw_renderer_open(8, 8);
    if (!w) { fprintf(stderr, "%s\n", bw_window_error()); exit(1); }
    good(bw_window_render_plan(w, NULL, 0, NULL, 0)); good(bw_window_dither(w, 0));
    return w;
}
static void add(BWWindow *w, const char *path, float p0) { good(bw_window_shader(w, path, p0, 0, 0, 0)); }
static void scale_to(BWWindow *w, int size) {
    BWRenderPass pass = {.kind = 0, .width = size, .height = size}; good(bw_window_render_plan(w, &pass, 1, NULL, 0));
}
static int encoded(double x) { x = fmax(0, fmin(1, x)); return (int)floor(255 * (x <= .0031308 ? 12.92 * x : 1.055 * pow(x, 1 / 2.4) - .055) + .5); }

static void color(BWWindow *w, double b, double g, double r) {
    read_pixels(w, pixels, 4);
    const uint8_t *p = pixels + (4 * 8 + 4) * 4; const double want[] = {b, g, r};
    for (int c = 0; c < 3; ++c) if (abs((int)p[c] - encoded(want[c])) > 1) { fprintf(stderr, "channel %d is %d, not %d\n", c, p[c], encoded(want[c])); abort(); }
    assert(p[3] == 255);
}
static void gray(BWWindow *w, double x) { color(w, x, x, x); }
static void again(BWWindow *w) { good(bw_window_redraw(w)); }
static uint64_t passes(BWWindow *w) { return bw_window_render_stats(w).video_passes; }
static int reloaded(BWWindow *w) {
    for (double end = seconds() + 10;; usleep(1000)) { int result = bw_window_shader_poll(w); if (result) return result; assert(seconds() < end); }
}
static void copy_file(const char *from, const char *to) {
    static char data[1 << 20]; FILE *in = fopen(from, "rb"), *out = fopen(to, "wb"); assert(in && out);
    size_t size = fread(data, 1, sizeof data, in); assert(size && size < sizeof data && fwrite(data, 1, size, out) == size);
    fclose(in); assert(fclose(out) == 0);
}
static void stages(const char **argv) {
    BWWindow *w = open_test(); BWGpu *g = bw_window_gpu(w); const double mixed = 128.0 / 255 * .75, want = .75 * (1 - mixed) + .25 * mixed;
    add(w, argv[3], 1); add(w, argv[9], .25f); add(w, argv[8], .5f); add(w, argv[7], .5f); scale_to(w, 5);
    good(bw_window_present(w, &frame)); gray(w, want);
    int widths[2] = {0};
    for (int i = 0; i < g->hooks.count; ++i) if (g->hooks.items[i].stage != BW_DISPLAY) widths[g->hooks.items[i].stage] = g->hook_images[i].width;
    assert(widths[0] == 8 && widths[1] == 5);
    uint64_t before = passes(w); again(w); assert(passes(w) == before);
    assert(bw_window_shader_reload(w) == 1 && reloaded(w) == 1); again(w); gray(w, want);
    assert(bw_window_shader_toggle(w) == 2); again(w); gray(w, 128.0 / 255);
    bw_window_close(w);
}
static void chains(int argc, const char **argv) {
    BWWindow *w = open_test();
    for (int i = 10; i < argc; ++i) if (bw_window_shader(w, argv[i], 1, 0, 0, 0) == 0) { fprintf(stderr, "%s was accepted\n", argv[i]); abort(); }
    for (int i = 0; i < 8; ++i) add(w, argv[1], 1);
    assert(bw_window_shader(w, argv[1], 1, 0, 0, 0) < 0);
    int profiled = bw_window_profile(w, 1); good(profiled);
    good(bw_window_present(w, &frame)); gray(w, 128.0 / 255);
    for (int i = 41; profiled && i < 49; ++i) assert(bw_window_pass_stats(w, i).invocations == 1);
    for (int i = 0; i < 64; ++i) luma[i] = (uint8_t)(32 + i / 8 * 20 + i % 8 * 3);
    good(bw_window_present(w, &frame)); read_pixels(w, pixels, 4);
    for (int i = 0; i < 64; ++i) for (int c = 0; c < 3; ++c) assert(abs((int)pixels[4 * i + c] - encoded(luma[i] / 255.0)) <= 1);
    uint64_t before = passes(w); again(w); assert(passes(w) == before);
    assert(bw_window_shader(w, argv[1], 1, 0, 0, 0) < 0); bw_window_close(w);
    memset(luma, 128, 64);
    w = open_test(); good(bw_window_shader(w, argv[6], .5f, 1, 0, 0)); good(bw_window_present(w, &frame)); gray(w, 128.0 / 255); bw_window_close(w);
    w = open_test(); good(bw_window_shader(w, argv[6], .5f, 1, 0, 0));
    { BWWindow *next = bw_renderer_open(bw_window_gpu(w)->offscreen.width, bw_window_gpu(w)->offscreen.height); assert(next);
      good(bw_gpu_adopt(bw_window_gpu(next), bw_window_gpu(w), NULL)); bw_window_close(w); good(bw_window_present(next, &frame)); gray(next, 128.0 / 255); bw_window_close(next); }
    w = open_test(); add(w, argv[2], .5f); add(w, argv[3], 1); good(bw_window_present(w, &frame)); gray(w, 1 - 128.0 / 255 * .5); bw_window_close(w);
    w = open_test(); add(w, argv[2], 0); uint8_t mask[64]; memset(mask, 255, 64);
    BWOverlayImage text = {.mask = mask, .width = 8, .height = 8, .stride = 8, .color = 0xffffff00};
    good(bw_window_overlay(w, &text, 1, 8, 8)); good(bw_window_present(w, &frame)); gray(w, 1); bw_window_close(w);
    w = open_test(); good(bw_window_shader(w, argv[4], 1, .3f, 0, 0));
    bw_window_frame_timing(w, 2.5, 1, 1, 0); good(bw_window_present(w, &frame)); color(w, .3, .1, .25);
    bw_window_frame_timing(w, 9, 1, 1, 1); again(w); color(w, .3, .1, .25);
    scale_to(w, 4); again(w); assert(bw_window_gpu(w)->hook_images[0].width == 4); color(w, .3, .1, .25); bw_window_close(w);
}
static void changes(const char **argv) {
    char folder[] = "/tmp/bulga-hooks-XXXXXX", a[64], b[64]; assert(mkdtemp(folder));
    snprintf(a, sizeof a, "%s/first", folder); snprintf(b, sizeof b, "%s/second", folder); copy_file(argv[2], a); copy_file(argv[2], b);
    BWWindow *w = open_test(); const double x = 128.0 / 255;
    assert(bw_window_shader_toggle(w) == 0 && bw_window_shader_reload(w) == 0 && bw_window_shader_poll(w) == 0);
    add(w, a, .5f); add(w, b, .25f); good(bw_window_present(w, &frame)); gray(w, x * .125);
    float lut[32]; for (int i = 0; i < 32; ++i) lut[i] = i % 4 == 3 ? 1 : (float)(1 - (i / 4 >> i % 4 & 1));
    good(bw_window_lut(w, lut, 2, (video_Main_LutParameters){.red_scale = 1, .green_scale = 1, .blue_scale = 1, .linear = 1, .strength = 1}));
    again(w); gray(w, 1 - x * .125);
    good(bw_window_lut_settings(w, 1, .5f)); again(w); gray(w, .5);
    good(bw_window_lut_settings(w, 0, 1)); assert(bw_window_shader_toggle(w) == 2); again(w); gray(w, x);
    uint64_t before = passes(w); again(w); assert(passes(w) == before);
    scale_to(w, 4); again(w); gray(w, x);
    assert(bw_window_shader_toggle(w) == 1); again(w); gray(w, x * .125);
    copy_file(argv[1], a); FILE *broken = fopen(b, "w"); fputs("broken", broken); fclose(broken); before = passes(w);
    assert(bw_window_shader_reload(w) == 1 && bw_window_shader_reload(w) == 2 && reloaded(w) == -1 && strstr(bw_window_error(), "/second"));
    again(w); assert(passes(w) == before); gray(w, x * .125);
    copy_file(argv[2], b); assert(bw_window_shader_reload(w) == 1 && reloaded(w) == 1); again(w); gray(w, x * .25);
    copy_file(argv[3], a); copy_file(argv[1], b);
    assert(bw_window_shader_reload(w) == 1 && bw_window_shader_toggle(w) == 2 && reloaded(w) == 1); again(w); gray(w, x);
    assert(bw_window_shader_toggle(w) == 1); again(w); gray(w, 1 - x);
    assert(bw_window_shader_reload(w) == 1); bw_window_close(w);
    unlink(a); unlink(b); rmdir(folder);
}
int main(int argc, const char **argv) {
    assert(argc >= 10);
    memset(luma, 128, 64); memset(chroma, 128, 64);
    stages(argv); chains(argc, argv); changes(argv);
    puts("Vulkan shader packages: stages, order, settings, subtitles, LUT, redraw, resize, reload and invalid files passed");
}
