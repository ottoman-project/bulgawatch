#include "../native/window.m"
#include "../native/cover.m"
#include <assert.h>

static NSBitmapImageRep *load(NSString *folder, NSString *name) {
    NSBitmapImageRep *image = (NSBitmapImageRep *)[NSBitmapImageRep imageRepWithContentsOfFile:[folder stringByAppendingPathComponent:name]];
    if (!image) { printf("missing %s\n", name.UTF8String); abort(); }
    assert([image.colorSpace isEqual:NSColorSpace.sRGBColorSpace] && !image.hasAlpha);
    return image;
}
static void pixel(NSBitmapImageRep *image, int x, int y, NSUInteger *p) { [image getPixel:p atX:x y:y]; }
int main(int argc, char **argv) {
    @autoreleasepool {
        assert(argc >= 3);
        enum { W = BW_COVER_WIDTH, H = BW_COVER_HEIGHT };
        NSString *folder = @(argv[1]);
        uint8_t *planes = malloc(3 * W * H), *again = malloc(3 * W * H);
        CFTimeInterval started = CACurrentMediaTime();
        enum { SIDE = 32 };
        static uint8_t art[4 * SIDE * SIDE];
        for (int i = 0; i < SIDE * SIDE; ++i) art[4 * i] = 255;
        assert(bw_cover(argv[2], planes, NULL, 0, 0) == 0);
        assert(bw_cover(argv[2], planes, art, SIDE, SIDE) == 0 && bw_cover(argv[2], again, art, SIDE, SIDE) == 0 && !memcmp(planes, again, 3 * W * H));
        printf("cover %.0f ms\n", (CACurrentMediaTime() - started) * 500);
        size_t middle = (size_t)(H - 650) * W + W / 2;
        int red = planes[2 * W * H + middle], green = planes[middle], blue = planes[W * H + middle];
        printf("cover center %d %d %d\n", red, green, blue);
        assert(red > 200 && green < 60 && blue < 60);

        BWWindow *w = bw_renderer_open(640, 360);
        assert(w && bw_window_capture(w, W, H) < 0);
        BWRenderPass plan = {.kind = 0, .width = 640, .height = 360};
        assert(!bw_window_render_plan(w, &plan, 1, NULL, 0));
        BWVideoFrame frame = {.planes = {planes, planes + W * H, planes + 2 * W * H}, .strides = {W, W, W}, .display_aspect = 16.0 / 9,
            .color = {.width = W, .height = H, .chroma_width = W, .chroma_height = H, .subsample_x = 1, .subsample_y = 1, .luma_scale = 1 / 255.0f, .chroma_scale = 1 / 255.0f,
                .kr = .2126f, .kb = .0722f, .transfer = 13, .primaries = 1, .sample_bytes = 1, .sample_mask = 255, .gbr = 1}};
        assert(bw_window_present(w, &frame) == 0);
        bw_window_osd_text_opacity(w, 1);
        BWOsdPrimitive notice = {.p = {.x = 0, .y = 0, .width = 640, .height = 360, .canvas_width = 640, .canvas_height = 360, .color = 0xffffff00}};
        assert(!bw_window_osd_shapes(w, &notice, 1, 1));

        assert(!bw_window_capture(w, W, H) && bw_window_capture(w, W, H) < 0);
        BWExtent extent = bw_window_extent(w, 16.0 / 9);
        assert(extent.width == W && extent.height == H);
        plan.width = W; plan.height = H;
        assert(!bw_window_render_plan(w, &plan, 1, NULL, 0));
        assert(!bw_window_overlay(w, NULL, 0, 0, 0) && !bw_window_capture_save(w, argv[1], "plain 00-12"));
        uint8_t mask[100 * 40]; memset(mask, 255, sizeof mask);
        BWOverlayImage caption = {.mask = mask, .width = 100, .height = 40, .stride = 100, .x = 900, .y = 1000, .color = 0x00ff0000};
        assert(!bw_window_overlay(w, &caption, 1, W, H) && !bw_window_capture_save(w, argv[1], "plain 00-12"));
        assert(!bw_window_capture(w, 0, 0) && bw_window_capture_save(w, argv[1], "late") < 0);
        extent = bw_window_extent(w, 16.0 / 9);
        assert(extent.width == 640 && state(w)->osd_text_opacity == 1);
        assert(bw_window_redraw(w) == 0);
        bw_window_close(w);

        NSBitmapImageRep *plain = load(folder, @"plain 00-12.png"), *captioned = load(folder, @"plain 00-12 2.png");
        assert(plain.pixelsWide == W && plain.pixelsHigh == H);
        int worst = 0;
        for (int y = 5; y < H; y += 13) for (int x = 3; x < W; x += 7) {
            NSUInteger p[4], c[4]; pixel(plain, x, y, p); pixel(captioned, x, y, c);
            size_t i = (size_t)y * W + x;
            worst = MAX(worst, abs((int)p[0] - planes[2 * W * H + i]));
            worst = MAX(worst, abs((int)p[1] - planes[i]));
            worst = MAX(worst, abs((int)p[2] - planes[W * H + i]));
            BOOL inside = x >= 900 && x < 1000 && y >= 1000 && y < 1040;
            assert(inside ? c[0] < 4 && c[1] > 250 && c[2] < 4 : c[0] == p[0] && c[1] == p[1] && c[2] == p[2]);
        }
        printf("screenshot passed, largest difference %d\n", worst);
        assert(worst <= 1);
        free(planes); free(again);
    }
    return 0;
}
