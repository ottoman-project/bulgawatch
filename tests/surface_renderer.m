#include "../native/window.m"
#include <assert.h>

enum { W = 49, H = 37, CW = 25, CH = 19, ACROSS = 64, DOWN = 48, LEFT = 4, TOP = 6 };

static NSData *drawn(BWWindow *w) {
    BWWindowState *s = state(w); id<MTLTexture> image = s->offscreen;
    NSUInteger row = image.width * 8;
    id<MTLBuffer> buffer = [s->device newBufferWithLength:row * image.height options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> commands = [s->queue commandBuffer]; id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
    assert(image.pixelFormat == MTLPixelFormatRGBA16Float);
    [copy copyFromTexture:image sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0, 0, 0) sourceSize:MTLSizeMake(image.width, image.height, 1)
        toBuffer:buffer destinationOffset:0 destinationBytesPerRow:row destinationBytesPerImage:row * image.height];
    [copy endEncoding]; [commands commit]; [commands waitUntilCompleted];
    assert(commands.status == MTLCommandBufferStatusCompleted);
    return [NSData dataWithBytes:buffer.contents length:buffer.length];
}
static CVPixelBufferRef hold(const uint16_t *y, const uint16_t *cb, const uint16_t *cr, int deep) {
    CVPixelBufferRef image = NULL; NSDictionary *options = @{(id)kCVPixelBufferIOSurfacePropertiesKey: @{}};
    OSType kind = deep ? kCVPixelFormatType_420YpCbCr10BiPlanarVideoRange : kCVPixelFormatType_420YpCbCr8BiPlanarVideoRange;
    assert(CVPixelBufferCreate(NULL, ACROSS, DOWN, kind, (__bridge CFDictionaryRef)options, &image) == kCVReturnSuccess);
    CVPixelBufferLockBaseAddress(image, 0);
    for (int plane = 0; plane < 2; ++plane) {
        uint8_t *base = CVPixelBufferGetBaseAddressOfPlane(image, plane); size_t row = CVPixelBufferGetBytesPerRowOfPlane(image, plane);
        int columns = ACROSS, rows = plane ? DOWN / 2 : DOWN;
        for (int v = 0; v < rows; ++v) for (int u = 0; u < columns; ++u) {
            int x = plane ? u / 2 - LEFT / 2 : u - LEFT, z = plane ? v - TOP / 2 : v - TOP; uint16_t value = deep ? 1000 : 250;
            if (x >= 0 && z >= 0 && x < (plane ? CW : W) && z < (plane ? CH : H)) value = plane ? (u % 2 ? cr : cb)[z * CW + x] : y[z * W + x];
            if (deep) ((uint16_t *)(void *)(base + v * row))[u] = value << 6; else base[v * row + u] = value;
        }
    }
    CVPixelBufferUnlockBaseAddress(image, 0);
    return image;
}
static void check(BWWindow *w, int deep, int deband, uint32_t transfer, uint32_t seed) {
    static uint16_t y[W * H], cb[CW * CH], cr[CW * CH]; static uint8_t bytes[3][W * H * 2];
    uint32_t r = seed; int limit = deep ? 1023 : 255;
    #define NEXT (r = r * 1664525u + 1013904223u, (r >> 12) & limit)
    for (int i = 0; i < W * H; ++i) y[i] = NEXT;
    for (int i = 0; i < CW * CH; ++i) { cb[i] = NEXT; cr[i] = NEXT; }
    const uint16_t *source[3] = {y, cb, cr};
    for (int p = 0; p < 3; ++p) for (int i = 0; i < (p ? CW * CH : W * H); ++i) {
        if (deep) memcpy(bytes[p] + 2 * i, &source[p][i], 2); else bytes[p][i] = source[p][i];
    }
    float unit = deep ? 4 : 1; int size = deep ? 2 : 1;
    BWVideoFrame planes = {.planes = {bytes[0], bytes[1], bytes[2]}, .strides = {W * size, CW * size, CW * size}, .display_aspect = 1,
        .color = {.width = W, .height = H, .chroma_width = CW, .chroma_height = CH, .subsample_x = 2, .subsample_y = 2, .chroma_origin_y = .5f,
            .luma_offset = 16 * unit, .luma_scale = 1 / (219 * unit), .chroma_scale = 1 / (224 * unit), .kr = .2126f, .kb = .0722f,
            .transfer = transfer, .primaries = 1, .sample_bytes = size, .sample_mask = limit, .chroma_center = 128 * unit}};
    CVPixelBufferRef image = hold(y, cb, cr, deep);
    BWVideoFrame surface = planes;
    memset(surface.planes, 0, sizeof surface.planes); memset(surface.strides, 0, sizeof surface.strides);
    surface.surface = image; surface.left = LEFT; surface.top = TOP;
    if (deep) surface.color.big_endian = 2;
    assert(bw_window_deband(w, deband) == 0);
    assert(bw_window_present(w, &planes) == 0); NSData *expected = drawn(w);
    assert(bw_window_present(w, &surface) == 0); CVPixelBufferRelease(image);
    NSData *direct = drawn(w);
    assert([direct isEqual:expected]);
    assert(bw_window_redraw(w) == 0 && [drawn(w) isEqual:direct]);
    assert(bw_window_present(w, &planes) == 0 && [drawn(w) isEqual:expected]);
}
int main(void) {
    @autoreleasepool {
        BWWindow *w = bw_renderer_open(W, H); assert(w && bw_window_takes_surfaces(w));
        BWQualityOptions q = {.strength = 3, .radius = 16, .grain = 2, .cubic = 1, .output = 1, .percentile = 100};
        assert(bw_window_quality(w, q) == 0 && bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
        for (int i = 0; i < 16; ++i) check(w, i & 1, i >> 1 & 1, i & 4 ? 1 : 8, i + 1);
        bw_window_close(w);
        puts("pictures in video memory match pictures in planes");
    }
}
