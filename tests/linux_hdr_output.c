#include "../native/linux/gpu.c"
#define NO_READING
#include "vulkan_pixels.h"

enum { SIDE = 8, COLORS = 14 };
static double decode(double x) { double v = pow(x, 1 / 78.84375); return 10000 * pow(fmax(v - .8359375, 0) / (18.8515625 - 18.6875 * v), 1 / .1593017578125); }
static double encode_light(double nits) { double v = pow(nits / 10000, .1593017578125); return pow((.8359375 + 18.8515625 * v) / (1 + 18.6875 * v), 78.84375); }
static uint32_t pixels[(COLORS + 1) * SIDE * SIDE];
static double channel(int x, int y, int c) { return (pixels[y * COLORS * SIDE + x] >> (10 * c) & 1023) / 1023.0; }

static void draw(BWWindow *w, const BWVideoFrame *frame, const BWScene *scene) {
    BWGpu *g = bw_window_gpu(w); Image target = {0}; Block copy = {0}; Frame *f = &g->frames[CAPTURE];
    int width = COLORS * SIDE, height = SIDE;
    assert(take_picture(g, frame) == 0 && fit(g, &target, width, height, HDR_FORMAT) == 0 && reserve(g, &copy, sizeof pixels, READ) == 0);
    assert(start(g, f, scene) == 0 && encode(g, scene, &target, OUTPUT_PQ, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL) == 0);
    VkBufferImageCopy area = {.imageSubresource = {VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1}, .imageExtent = {(uint32_t)width, (uint32_t)height, 1}};
    vkCmdCopyImageToBuffer(f->commands, target.image, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, copy.buffer, 1, &area);
    wait_memory(g, VK_PIPELINE_STAGE_2_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_HOST_BIT, VK_ACCESS_2_HOST_READ_BIT);
    assert(submit(g, f, VK_NULL_HANDLE, VK_NULL_HANDLE) == 0 && wait_for(g, f->serial) == 0);
    memcpy(pixels, copy.data, (size_t)width * (size_t)height * 4); drop_image(g, &target); drop_block(g, &copy);
}

int main(void) {
    setbuf(stdout, NULL);
    static const double colors[COLORS][3] = {{0, 0, 0}, {.05, .05, .05}, {.2, .2, .2}, {.4, .4, .4}, {.508, .508, .508}, {.581, .581, .581}, {.75, .75, .75}, {1, 1, 1},
        {.6, .5, .5}, {.5, .6, .45}, {.45, .5, .65}, {.7, .3, .3}, {.3, .7, .3}, {.3, .3, .7}};
    static uint16_t planes[3][COLORS * SIDE * SIDE];
    int width = COLORS * SIDE;
    for (int y = 0; y < SIDE; ++y) for (int x = 0; x < width; ++x) {
        const double *c = colors[x / SIDE]; double luma = .2627 * c[0] + .678 * c[1] + .0593 * c[2];
        planes[0][y * width + x] = (uint16_t)lround(65535 * (luma * 219 + 16) / 255);
        planes[1][y * width + x] = (uint16_t)lround(65535 * ((c[2] - luma) / 1.8814 * 224 + 128) / 255);
        planes[2][y * width + x] = (uint16_t)lround(65535 * ((c[0] - luma) / 1.4746 * 224 + 128) / 255);
    }
    BWVideoFrame frame = {.planes = {(uint8_t *)planes[0], (uint8_t *)planes[1], (uint8_t *)planes[2]}, .strides = {width * 2, width * 2, width * 2}, .display_aspect = COLORS,
        .color = {.width = width, .height = SIDE, .chroma_width = width, .chroma_height = SIDE, .subsample_x = 1, .subsample_y = 1, .luma_offset = 16 * 257,
            .luma_scale = 255.f / 219 / 65535, .chroma_scale = 255.f / 224 / 65535, .kr = .2627f, .kb = .0593f, .transfer = 16, .primaries = 9,
            .sample_bytes = 2, .sample_mask = 65535, .chroma_center = 128 * 257}};
    BWWindow *w = bw_renderer_open(width, SIDE);
    if (!w) { fprintf(stderr, "%s\n", bw_window_error()); return 1; }
    video_Main_ToneParameters tone = {.peak = 1000, .hdr = 1};
    assert(bw_window_quality(w, (BWQualityOptions){.output = 2, .radius = 16, .percentile = 100}) == 0 && bw_window_dither(w, 0) == 0 && bw_window_tone(w, &tone, 1) == 0);
    assert(bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
    static uint8_t mask[SIDE * SIDE]; memset(mask, 255, sizeof mask);
    BWOverlayImage label = {.mask = mask, .width = SIDE, .height = SIDE, .x = 0, .y = 0, .color = 0xffffff00};
    const Masks none = {0}, labels = {.images = &label, .count = 1, .bytes = mask, .size = sizeof mask, .width = width, .height = SIDE, .version = 1};
    const Shapes no_shapes = {0};
    for (int covered = 0; covered < 2; ++covered) {
        BWScene scene = {.size = {width, SIDE}, .video = {width, SIDE}, .subtitles = &none, .labels = covered ? &labels : &none, .text = &none,
            .controls = &no_shapes, .notice = &no_shapes, .opacity = covered ? 1 : 0};
        draw(w, &frame, &scene);
        double worst = 0, light = 0;
        for (int i = covered; i < COLORS; ++i) {
            const double *c = colors[i]; double most = fmax(c[0], fmax(c[1], c[2]));
            for (int k = 0; k < 3; ++k) {
                double got = channel(i * SIDE + SIDE / 2, SIDE / 2, k);
                if (getenv("SHOW_COLORS")) printf("%2d.%d %.1f, not %.1f\n", i, k, got * 1023, c[k] * 1023);
                // The renderer keeps half floats, so a dark channel of a bright color is only as exact as the bright one.
                if (i < 11) worst = fmax(worst, fabs(got - c[k]) * 1023);
                light = fmax(light, fabs(decode(got) - decode(c[k])) / fmax(1, decode(most)));
            }
        }
        printf("%s: worst code %.2f of 1023, worst light %.4f\n", covered ? "with controls" : "alone", worst, light);
        assert(worst < 1 && light < .01);
        double white = channel(SIDE / 2, SIDE / 2, 1) * 1023;
        if (covered) { printf("controls: %.0f\n", white); assert(fabs(white - 1023 * encode_light(203)) < 1.5); }
        if (!covered) {
            tone.hdr = 0; assert(bw_window_tone(w, &tone, 0) == 0);
            BWVideoFrame plain = frame; plain.color.transfer = 1; plain.color.primaries = 1;
            draw(w, &plain, &scene);
            white = channel(7 * SIDE + SIDE / 2, SIDE / 2, 1) * 1023; printf("SDR white: %.0f\n", white);
            assert(fabs(white - 1023 * encode_light(203)) < 1.5);
            tone.hdr = 1; assert(bw_window_tone(w, &tone, 1) == 0);
        }
    }
    assert(!bw_window_gpu(w)->broken); bw_window_close(w);
    return 0;
}
