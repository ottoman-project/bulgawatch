#ifdef __APPLE__
#include "../native/window.m"
#else
#include "../native/linux/gpu.c"
#endif
#include <assert.h>

#ifndef COUNT
#define COUNT(list) (sizeof (list) / sizeof *(list))
#endif
static FILE *file;
static int drawn;
#ifdef __APPLE__
static void read_pixels(BWWindow *w, uint8_t *to, int bytes) {
    BWWindowState *s = state(w); id<MTLTexture> image = s->offscreen; NSUInteger stride = image.width * (NSUInteger)bytes;
    id<MTLBuffer> buffer = [s->device newBufferWithLength:stride * image.height options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> commands = [s->queue commandBuffer]; id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
    [copy copyFromTexture:image sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0, 0, 0) sourceSize:MTLSizeMake(image.width, image.height, 1)
        toBuffer:buffer destinationOffset:0 destinationBytesPerRow:stride destinationBytesPerImage:stride * image.height];
    [copy endEncoding]; [commands commit]; [commands waitUntilCompleted];
    memcpy(to, buffer.contents, stride * image.height);
}
#else
#include "vulkan_pixels.h"
#endif

enum { SOURCE_W = 48, SOURCE_H = 32, WIDTH = 60, HEIGHT = 40 };
static uint8_t samples[3][SOURCE_W * SOURCE_H * 2];
static BWVideoFrame picture(int depth, int subsampled, uint32_t transfer, uint32_t primaries, int seed) {
    int cw = subsampled ? SOURCE_W / 2 : SOURCE_W, ch = subsampled ? SOURCE_H / 2 : SOURCE_H, bytes = depth > 8 ? 2 : 1;
    uint32_t random = 12345u + (uint32_t)seed, most = (1u << depth) - 1;
    for (int plane = 0; plane < 3; ++plane) {
        int w = plane ? cw : SOURCE_W, h = plane ? ch : SOURCE_H;
        for (int y = 0; y < h; ++y) for (int x = 0; x < w; ++x) {
            random = random * 1103515245u + 12345u;
            double value = plane ? 0.5 + 0.35 * sin(x * 0.35 * plane + y * 0.21 + seed) : (x < w / 3 ? (double)x / w * 2 : x < 2 * w / 3 ? ((x ^ y) & 4 ? 0.85 : 0.15) : (double)y / h);
            value += ((random >> 16 & 255) / 255.0 - 0.5) * 0.02;
            uint32_t code = (uint32_t)(fmax(0, fmin(1, value)) * most + 0.5); int at = y * w + x;
            if (bytes == 1) samples[plane][at] = (uint8_t)code; else { samples[plane][at * 2] = (uint8_t)code; samples[plane][at * 2 + 1] = (uint8_t)(code >> 8); }
        }
    }
    double unit = 1.0 / most, part = most / 255.0;
    return (BWVideoFrame){.planes = {samples[0], samples[1], samples[2]}, .strides = {SOURCE_W * bytes, cw * bytes, cw * bytes}, .display_aspect = 1.5,
        .color = {.width = SOURCE_W, .height = SOURCE_H, .chroma_width = cw, .chroma_height = ch, .subsample_x = (float)(subsampled + 1), .subsample_y = (float)(subsampled + 1),
            .chroma_origin_y = subsampled ? 0.5f : 0, .luma_offset = (float)(16 * part * unit), .luma_scale = (float)(unit * 255 / 219), .chroma_scale = (float)(unit * 255 / 224),
            .kr = primaries == 9 ? 0.2627f : 0.2126f, .kb = primaries == 9 ? 0.0593f : 0.0722f, .transfer = transfer, .primaries = primaries,
            .sample_bytes = (uint32_t)bytes, .sample_mask = most, .chroma_center = (float)(128 * part)}};
}
static void check_call(int32_t result) { if (result < 0) { fprintf(stderr, "%s\n", bw_window_error()); exit(1); } }
static int width = WIDTH, height = HEIGHT;
static BWWindow *open_window(BWQualityOptions q) {
    BWWindow *w = bw_renderer_open(width, height);
    if (!w) { fprintf(stderr, "%s\n", bw_window_error()); exit(1); }
    if (!q.radius) q.radius = 16;
    if (!q.strength) q.strength = 3;
    if (!q.percentile) q.percentile = 100;
    check_call(bw_window_quality(w, q)); check_call(bw_window_dither(w, 0));
    return w;
}
static void keep(BWWindow *w, const char *name, int bytes) {
    static uint8_t pixels[4 * SOURCE_W * SOURCE_H * 8]; int32_t head[3] = {width, height, bytes}; char title[32] = {0};
    read_pixels(w, pixels, bytes);
    snprintf(title, sizeof title, "%s", name);
    fwrite(title, 1, sizeof title, file); fwrite(head, 1, sizeof head, file); fwrite(pixels, (size_t)bytes, (size_t)(width * height), file);
    ++drawn;
}

typedef struct { float weights[65536]; int used; } Filters;
static BWRenderPass add_axis(Filters *f, int axis, int from, int to, int across, float antiring) {
    double ratio = (double)from / to, wide = ratio > 1 ? ratio : 1; int taps = (int)ceil(6 * wide);
    BWRenderPass pass = {.kind = 1, .axis = axis, .width = axis ? across : to, .height = axis ? to : across, .row_offset = f->used, .antiring = antiring, .taps = taps};
    for (int i = 0; i < to; ++i, f->used += BW_ROW(taps)) {
        double center = (i + 0.5) * ratio - 0.5, sum = 0; int low = (int)floor(center - 3 * wide) + 1; float *row = f->weights + f->used;
        assert(f->used + BW_ROW(taps) <= (int)COUNT(f->weights)); memset(row, 0, sizeof *row * BW_ROW(taps)); row[0] = (float)low;
        for (int k = 0; k < taps; ++k) {
            double x = fabs(low + k - center) / wide, v = x < 1e-6 ? 1 : x < 3 ? sin(M_PI * x) / (M_PI * x) * sin(M_PI * x / 3) / (M_PI * x / 3) : 0;
            row[1 + k] = (float)v; sum += v;
        }
        for (int k = 0; k < taps; ++k) row[1 + k] = (float)(row[1 + k] / sum);
    }
    return pass;
}
static void plan_with(BWWindow *w, const BWRenderPass *passes, int count, const Filters *f) {
    check_call(bw_window_render_plan(w, passes, count, f && f->used ? f->weights : NULL, f ? f->used : 0));
}
static const BWRenderPass whole = {.kind = 0, .width = WIDTH, .height = HEIGHT};
static void colors(void) {
    static const struct { const char *name; int depth, subsampled; uint32_t transfer, primaries; } cases[] = {
        {"bt709", 8, 1, 1, 1}, {"bt709-444", 8, 0, 1, 1}, {"bt601", 8, 1, 6, 6}, {"srgb-10", 10, 1, 13, 1}, {"gamma22", 8, 1, 4, 5}, {"gamma28", 8, 1, 5, 5},
        {"linear-12", 12, 0, 8, 1}, {"bt2020-10", 10, 1, 14, 9}, {"pq", 10, 1, 16, 9}, {"hlg", 10, 1, 18, 9}, {"p3-16", 16, 0, 13, 12}};
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) for (int cubic = 0; cubic < 2; ++cubic) for (int deband = 0; deband < 2; ++deband) {
        BWWindow *w = open_window((BWQualityOptions){.cubic = cubic, .output = 2, .grain = deband * 4, .strength = 20}); char name[32];
        plan_with(w, &whole, 1, NULL); check_call(bw_window_deband(w, deband));
        BWVideoFrame f = picture(cases[i].depth, cases[i].subsampled, cases[i].transfer, cases[i].primaries, (int)i);
        check_call(bw_window_present(w, &f));
        snprintf(name, sizeof name, "color %s%s%s", cases[i].name, cubic ? " cubic" : "", deband ? " deband" : "");
        keep(w, name, 8); bw_window_close(w);
    }
}
static void scaling(void) {
    static Filters f; BWVideoFrame p = picture(8, 1, 1, 1, 3);
    for (int soft = 0; soft < 2; ++soft) {
        float limit = soft ? 0.7f : 0; BWWindow *w; BWRenderPass passes[4]; int n;
#define SIGMOID(axis_, w_, h_) if (soft) passes[n++] = (BWRenderPass){.kind = 4, .axis = axis_, .width = w_, .height = h_}
        for (int kind = 0; kind < 4; ++kind) {
            width = kind == 1 || kind == 3 ? 2 * SOURCE_W : WIDTH; height = kind == 0 ? HEIGHT / 2 : kind == 1 ? SOURCE_H / 2 : kind == 2 ? HEIGHT : 2 * SOURCE_H;
            w = open_window((BWQualityOptions){.output = 2}); p.display_aspect = (double)width / height; f.used = n = 0;
            SIGMOID(0, SOURCE_W, SOURCE_H);
            if (kind == 0) {
                passes[n++] = add_axis(&f, 0, SOURCE_W, WIDTH, SOURCE_H, limit);
                passes[n++] = add_axis(&f, 1, SOURCE_H, HEIGHT / 2, WIDTH, 0);
                SIGMOID(1, WIDTH, HEIGHT / 2);
            } else if (kind == 1) {
                for (int i = 0; i < 12; ++i) f.weights[i] = (float)(cos(i * 0.5) / 6);
                f.used = 12;
                passes[n++] = (BWRenderPass){.kind = 6, .axis = 0, .width = 2 * SOURCE_W, .height = SOURCE_H, .antiring = limit};
                passes[n++] = (BWRenderPass){.kind = 6, .axis = 1, .width = 2 * SOURCE_W, .height = SOURCE_H / 2, .antiring = limit};
                SIGMOID(1, 2 * SOURCE_W, SOURCE_H / 2);
            } else if (kind == 2) {
                passes[n++] = (BWRenderPass){.kind = 3, .width = WIDTH, .height = HEIGHT, .antiring = limit};
                SIGMOID(1, WIDTH, HEIGHT);
            } else {
                f.used = 120;
                for (int i = 0; i < 30; ++i) { f.weights[4 * i] = (float)(i % 6 - 2); f.weights[4 * i + 1] = (float)(i / 6 - 2); f.weights[4 * i + 2] = (float)(1.0 / 30 + 0.02 * sin(i)); f.weights[4 * i + 3] = 0; }
                passes[n++] = (BWRenderPass){.kind = 5, .width = 2 * SOURCE_W, .height = 2 * SOURCE_H, .antiring = limit};
                SIGMOID(1, 2 * SOURCE_W, 2 * SOURCE_H);
            }
            plan_with(w, passes, n, &f); check_call(bw_window_present(w, &p));
            char name[32]; snprintf(name, sizeof name, "scale %d%s", kind, soft ? " soft" : ""); keep(w, name, 8); bw_window_close(w);
        }
    }
    width = WIDTH; height = HEIGHT;
}
static void hdr(void) {
    BWRenderPass passes[] = {whole, {.kind = 2, .width = WIDTH, .height = HEIGHT}}; char name[32];
    for (uint32_t curve = 0; curve < 4; ++curve) {
        BWWindow *w = open_window((BWQualityOptions){.output = 2}); video_Main_ToneParameters tone = {.peak = 1000, .hdr = 1, .compress = curve % 2, .curve = curve};
        BWVideoFrame f = picture(10, 1, 16, 9, 1);
        plan_with(w, passes, 2, NULL); check_call(bw_window_tone(w, &tone, 1)); check_call(bw_window_present(w, &f));
        snprintf(name, sizeof name, "tone %u", curve); keep(w, name, 8); bw_window_close(w);
    }
    for (int percentile = 0; percentile < 2; ++percentile) {
        BWWindow *w = open_window((BWQualityOptions){.output = 2, .percentile = percentile ? 90 : 100}); video_Main_ToneParameters tone = {.peak = 1000, .hdr = 1};
        plan_with(w, passes, 2, NULL); check_call(bw_window_tone(w, &tone, 1)); check_call(bw_window_hdr_adaptive(w, 1));
        for (int i = 0; i < 3; ++i) {
            BWVideoFrame f = picture(10, 1, 16, 9, i * 7); f.color.luma_scale *= (float)(1 - i * 0.12);
            bw_window_frame_timing(w, i * 0.1, 1, 1, 0); check_call(bw_window_present(w, &f));
        }
        snprintf(name, sizeof name, "adaptive%s", percentile ? " 90%" : ""); keep(w, name, 8);
        BWRenderStats stats = bw_window_render_stats(w);
        printf("%s: peak %.1f from %d\n", name, stats.source_peak, stats.peak_source); bw_window_close(w);
    }
}
static void overlays(void) {
    BWWindow *w = open_window((BWQualityOptions){0}); BWVideoFrame f = picture(8, 1, 1, 1, 5); static uint8_t mask[20 * 12];
    for (int i = 0; i < (int)sizeof mask; ++i) mask[i] = (uint8_t)(i * 37);
    f.display_aspect = 1.2;
    BWRenderPass inner = {.kind = 0, .width = 48, .height = HEIGHT};
    plan_with(w, &inner, 1, NULL); check_call(bw_window_present(w, &f)); keep(w, "bars", 4);
    BWOverlayImage items[] = {{mask, 19, 11, 20, 3, 4, 0xff800000}, {mask + 5, 15, 12, 20, 20, 25, 0x20c0ff40}};
    check_call(bw_window_overlay(w, items, 2, 48, HEIGHT)); check_call(bw_window_redraw(w)); keep(w, "subtitles", 4);
    BWOsdPrimitive shapes[5];
    for (int i = 0; i < 5; ++i) shapes[i].p = (video_Main_OsdParameters){.x = 2 + 11.5f * (float)i, .y = 3 + 5.25f * (float)i, .width = 13, .height = 10, .canvas_width = WIDTH, .canvas_height = HEIGHT, .radius = 3, .kind = (uint32_t)i, .color = 0x40a0f010u + (uint32_t)i * 0x20000000u};
    check_call(bw_window_osd_shapes(w, shapes, 5, 0)); check_call(bw_window_osd_shapes(w, shapes + 2, 1, 1)); check_call(bw_window_osd_labels(w, items, 1, WIDTH, HEIGHT)); check_call(bw_window_osd_text(w, items + 1, 1, WIDTH, HEIGHT));
    bw_window_osd_opacity(w, 0.8f); bw_window_osd_text_opacity(w, 0.5f); check_call(bw_window_redraw(w)); keep(w, "controls", 4);
    bw_window_osd_opacity(w, 0); bw_window_osd_text_opacity(w, 0); check_call(bw_window_overlay(w, NULL, 0, 0, 0));
    for (int mode = 0; mode < 3; ++mode) { char name[32]; check_call(bw_window_dither(w, mode)); check_call(bw_window_redraw(w)); snprintf(name, sizeof name, "dither %d", mode); keep(w, name, 4); }
    static float table[17 * 17 * 17 * 4];
    for (int i = 0; i < 17 * 17 * 17; ++i) { double r = i % 17 / 16.0, g = i / 17 % 17 / 16.0, b = i / 289 / 16.0; float *t = table + 4 * i; t[0] = (float)(r * r); t[1] = (float)(0.5 * g + 0.5 * b); t[2] = (float)(1 - r * b); t[3] = 1; }
    video_Main_LutParameters lut = {.strength = 0.8f, .red_scale = 1, .green_scale = 1, .blue_scale = 1};
    check_call(bw_window_dither(w, 0)); check_call(bw_window_lut(w, table, 17, lut)); check_call(bw_window_redraw(w)); keep(w, "lut", 4);
    check_call(bw_window_lut_settings(w, 0, 0.8f)); check_call(bw_window_redraw(w)); keep(w, "lut off", 4);
    bw_window_invalidate(w, 1); check_call(bw_window_redraw(w)); keep(w, "cleared", 4);
    bw_window_close(w);
}
#ifndef __APPLE__
static void time_frames(int large) {
    int w = large ? 3840 : 1920, h = w * 9 / 16, bytes = large ? 2 : 1; size_t size = (size_t)w * (size_t)h * (size_t)bytes;
    uint8_t *data = malloc(size); for (size_t i = 0; i < size; ++i) data[i] = bytes == 2 && i & 1 ? (uint8_t)(1 + i / 4096 % 2) : (uint8_t)(i * 7 + i / 4096);
    BWVideoFrame f = picture(large ? 10 : 8, 1, large ? 16 : 1, large ? 9 : 1, 1);
    f.planes[0] = f.planes[1] = f.planes[2] = data; f.strides[0] = w * bytes; f.strides[1] = f.strides[2] = w / 2 * bytes; f.display_aspect = 16.0 / 9;
    f.color.width = (uint32_t)w; f.color.height = (uint32_t)h; f.color.chroma_width = (uint32_t)w / 2; f.color.chroma_height = (uint32_t)h / 2;
    width = 1280; height = 720;
    BWWindow *window = open_window((BWQualityOptions){.output = 0}); static Filters filters;
    BWRenderPass passes[] = {add_axis(&filters, 0, w, 1280, h, 0), add_axis(&filters, 1, h, 720, 1280, 0)};
    plan_with(window, passes, 2, &filters);
    if (large) { video_Main_ToneParameters tone = {.hdr = 1, .peak = 1000}; check_call(bw_window_tone(window, &tone, 1)); check_call(bw_window_hdr_adaptive(window, 1)); }
    check_call(bw_window_present(window, &f)); check_call(bw_window_profile(window, 1));
    double started = seconds(); int frames = 0;
    while (seconds() - started < 3) { bw_window_frame_timing(window, 1 + frames++ / 60.0, 1, 1, 0); check_call(bw_window_present(window, &f)); }
    printf("%.2f ms for each frame\n", (seconds() - started) * 1000 / frames);
    for (int i = 0; i < BW_RENDER_PROFILE_SLOTS; ++i) {
        BWRenderPassStats p = bw_window_pass_stats(window, i);
        if (p.samples) printf("%7.3f ms slot %d, kind %d, %dx%d\n", p.gpu_seconds * 1000 / (double)p.samples, i, p.kind, p.width, p.height);
    }
    bw_window_close(window); free(data);
}
#endif
int main(int argc, char **argv) {
    if (argc != 2 || !(file = fopen(argv[1], "wb"))) return 2;
#ifndef __APPLE__
    // NVIDIA's driver disappears after a process has unloaded it 19 times. This keeps it loaded.
    VkInstance spare; VkApplicationInfo about = {.sType = VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3};
    VkInstanceCreateInfo info = {.sType = VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &about};
    if (!vkCreateInstance(&info, NULL, &spare)) { uint32_t count = 0; vkEnumeratePhysicalDevices(spare, &count, NULL); }
    if (getenv("TIME_FRAMES")) { time_frames(getenv("TIME_FRAMES")[0] == '4'); return 0; }
    if (getenv("TIME_PIPELINES")) {
        BWWindow *w = open_window((BWQualityOptions){0}); BWGpu *g = bw_window_gpu(w); double all = seconds();
        for (uint32_t i = 0; i < video_entry_count; ++i) if (video_entries[i].stage == YUGO_STAGE_FRAGMENT) { double t = seconds(); assert(drawing(g, i)); printf("%7.1f ms %s\n", (seconds() - t) * 1000, video_entries[i].symbol); }
        printf("%7.1f ms together\n", (seconds() - all) * 1000); bw_window_close(w); return 0;
    }
#endif
    colors(); scaling(); hdr(); overlays();
    fclose(file); printf("%d pictures\n", drawn);
    return 0;
}
