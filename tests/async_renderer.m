#include "../native/window.m"
#include <assert.h>
#include <unistd.h>

@interface BWFailedCommand : NSObject
@end
@implementation BWFailedCommand
- (MTLCommandBufferStatus)status { return MTLCommandBufferStatusError; }
- (NSError *)error { return [NSError errorWithDomain:@"test GPU failure" code:1 userInfo:nil]; }
@end

static id<MTLSharedEvent> gate(BWWindowState *s) {
    id<MTLSharedEvent> event = [s->device newSharedEvent];
    assert(event);
    id<MTLCommandBuffer> commands = [s->queue commandBuffer];
    [commands encodeWaitForEvent:event value:1]; [commands commit];
    return event;
}
static id<MTLBuffer> readback(BWWindowState *s) {
    id<MTLBuffer> bytes = [s->device newBufferWithLength:256 * 8 options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> commands = [s->queue commandBuffer];
    id<MTLBlitCommandEncoder> blit = [commands blitCommandEncoder];
    [blit copyFromTexture:s->offscreen sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(8,8,1) toBuffer:bytes destinationOffset:0 destinationBytesPerRow:256 destinationBytesPerImage:256*8];
    [blit endEncoding]; [commands commit];
    return bytes;
}
static BWPresentation finish(BWWindow *w) {
    double deadline = CACurrentMediaTime() + 5;
    for (;;) {
        BWPresentation result = bw_window_complete(w);
        if (result.kind) return result;
        assert(CACurrentMediaTime() < deadline);
        usleep(1000);
    }
}
static void bounded(double start) { assert(CACurrentMediaTime() - start < .25); }
int main(void) { @autoreleasepool {
    BWWindow *w = bw_renderer_open(8, 8);
    if (!w) { fprintf(stderr, "%s\n", bw_window_error()); return 1; }
    BWWindowState *s = state(w); s->asynchronous = YES;
    assert(bw_window_frame_limit(w, 0) == -1 && bw_window_frame_limit(w, 3) == -1);
    assert(bw_window_frame_limit(w, 1) == 0);
    id<MTLSharedEvent> one = gate(s);
    assert(bw_window_redraw(w) == 0 && bw_window_pending(w) == 1);
    assert(bw_window_ready(w) == 1 && bw_window_frame_limit(w, 2) == -1);
    one.signaledValue = 1; assert(finish(w).kind == BW_PRESENT_REDRAW);
    assert(bw_window_frame_limit(w, 2) == 0);
    bw_window_reset_render_stats(w);
    int profiled = bw_window_profile(w, 1);
    assert(profiled >= 0);
    assert(bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
    assert(bw_window_dither(w, 0) == 0);
    uint8_t y[64], uv[64]; memset(y, 16, sizeof y); memset(uv, 128, sizeof uv);
    BWVideoFrame picture = {.planes = {y,uv,uv}, .strides = {8,8,8}, .display_aspect = 1,
        .color = {.width=8,.height=8,.chroma_width=8,.chroma_height=8,.sample_bytes=1,.sample_mask=255,
            .subsample_x=1,.subsample_y=1,.luma_offset=16,.luma_scale=1.0f/219,.chroma_scale=1.0f/224,
            .chroma_center=128,.kr=.2126f,.kb=.0722f,.transfer=1,.primaries=1}};
    uint8_t mask = 255;
    BWOverlayImage overlay = {.mask=&mask,.width=1,.height=1,.stride=1,.color=0xff000000};
    assert(bw_window_overlay(w, &overlay, 1, 8, 8) == 0);
    overlay.x = 1;
    assert(bw_window_osd_text(w, &overlay, 1, 8, 8) == 0);
    overlay.x = 2;
    assert(bw_window_osd_labels(w, &overlay, 1, 8, 8) == 0);
    BWOsdPrimitive panel = {.p={.x=3,.width=1,.height=1,.canvas_width=8,.canvas_height=8,.color=0x00ff0000}};
    assert(bw_window_osd_shapes(w, &panel, 1, 0) == 0);
    panel.p.x = 4;
    assert(bw_window_osd_shapes(w, &panel, 1, 1) == 0);
    bw_window_osd_opacity(w, 1);
    id<MTLBuffer> old_mask = s->overlay_masks, old_osd = s->osd_masks, old_labels = s->label_masks;
    id<MTLSharedEvent> blocked = gate(s);
    double start = CACurrentMediaTime();
    bw_window_frame_timing(w, 1.0, 7, 1.25, 0);
    assert(bw_window_present(w, &picture) == 0);
    id<MTLBuffer> black = readback(s);
    memset(y, 235, sizeof y); mask = 32;
    overlay.x = 0;
    assert(bw_window_overlay(w, &overlay, 1, 8, 8) == 0);
    overlay.x = 1;
    assert(bw_window_osd_text(w, &overlay, 1, 8, 8) == 0);
    overlay.x = 2;
    assert(bw_window_osd_labels(w, &overlay, 1, 8, 8) == 0);
    bw_window_osd_opacity(w, 0);
    bw_window_osd_text_opacity(w, 1);
    assert(old_labels != s->label_masks && *(uint8_t *)old_labels.contents == 255);
    assert(old_mask != s->overlay_masks && old_osd != s->osd_masks);
    assert(*(uint8_t *)old_mask.contents == 255 && *(uint8_t *)old_osd.contents == 255);
    bw_window_frame_timing(w, 2.0, 7, 1.25, 0);
    assert(bw_window_present(w, &picture) == 0);
    id<MTLBuffer> white = readback(s);
    bounded(start);
    assert(s->slots[0]->planes[0] != s->slots[1]->planes[0]);
    assert(s->slots[0]->trap != s->slots[1]->trap);
    assert(*(uint8_t *)s->slots[0]->planes[0].contents == 16);
    assert(*(uint8_t *)s->slots[1]->planes[0].contents == 235);
    if (profiled) assert(s->slots[0]->profile_buffer != s->slots[1]->profile_buffer);
    for (int i = 0; i < 100; ++i) {
        assert(bw_window_ready(w) == 1 && bw_window_redraw(w) == 1);
        assert(bw_window_complete(w).kind == BW_PRESENT_NONE);
    }
    BWRenderStats stats = bw_window_render_stats(w);
    assert(stats.in_flight == 2 && stats.in_flight_peak == 2 && stats.upload_samples == 2 && stats.wait.samples == 0);
    assert(stats.resource_bytes > stats.intermediate_bytes);
    bw_window_invalidate(w, 1);
    assert(!s->linear && !s->source_dirty && !s->video_dirty);
    blocked.signaledValue = 1;
    BWPresentation first = finish(w), second = finish(w);
    struct timespec observed; clock_gettime(CLOCK_MONOTONIC, &observed);
    double monotonic = observed.tv_sec + observed.tv_nsec / 1e9;
    assert(first.time <= second.time && second.time <= monotonic && monotonic - first.time < 1);
    assert(first.kind == BW_PRESENT_VIDEO && second.kind == BW_PRESENT_VIDEO && !first.displayed && !second.displayed);
    assert(first.pts == 1 && second.pts == 2 && first.generation == 7 && first.speed == 1.25);
    id<MTLCommandBuffer> copied = [s->queue commandBuffer]; [copied commit]; [copied waitUntilCompleted];
    assert(copied.status == MTLCommandBufferStatusCompleted);
    const uint8_t *a = black.contents, *b = white.contents;
    assert(a[1*4+2] <= 1 && a[2*4+2] >= 254 && a[3*4+1] >= 254 && a[4*4+1] <= 1);
    assert(b[1*4] < 250 && b[2*4] >= 254 && b[3*4] >= 254 && b[4*4] <= 1);
    for (int c = 0; c < 3; ++c) {
        assert(((uint8_t *)black.contents)[4*256 + 4*4 + c] <= 1);
        assert(((uint8_t *)white.contents)[4*256 + 4*4 + c] >= 254);
    }
    stats = bw_window_render_stats(w);
    assert(stats.completed == 2 && stats.stale == 2 && stats.in_flight == 0 && stats.gpu_samples == 2);
    assert(bw_window_present(w, &picture) == 0); assert(finish(w).displayed);
    uint64_t video_passes = bw_window_render_stats(w).video_passes;
    assert(bw_window_redraw(w) == 0); assert(finish(w).kind == BW_PRESENT_REDRAW);
    assert(bw_window_render_stats(w).video_passes == video_passes);
    // The first paused deband toggle reads luma from the last upload. Queue
    // a new frame into that upload slot before the GPU performs the read.
    assert(bw_window_present(w, &picture) == 0 && finish(w).displayed);
    assert(!s->unpacked[0]);
    id<MTLBuffer> last_luma = s->planes[0];
    blocked = gate(s);
    assert(bw_window_deband(w, 1) == 0 && bw_window_redraw(w) == 0);
    assert(s->unpacked[0] && s->planes[0] == last_luma);
    id<MTLBuffer> paused = readback(s);
    memset(y, 16, sizeof y);
    assert(bw_window_present(w, &picture) == 0);
    assert(s->planes[0] != last_luma && *(uint8_t *)last_luma.contents == 235);
    blocked.signaledValue = 1;
    assert(finish(w).kind == BW_PRESENT_REDRAW && finish(w).displayed);
    assert(((uint8_t *)paused.contents)[4*256 + 4*4] >= 254);
    assert(bw_window_deband(w, 0) == 0);
    blocked = gate(s);
    assert(bw_window_redraw(w) == 0);
    id<MTLTexture> old_composition = s->composition;
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm width:4 height:4 mipmapped:NO];
    d.usage = MTLTextureUsageRenderTarget; s->offscreen = [s->device newTextureWithDescriptor:d];
    bw_window_invalidate(w, 0);
    BWRenderPass pass = {.width=4,.height=4};
    assert(bw_window_render_plan(w, &pass, 1, NULL, 0) == 0);
    assert(bw_window_redraw(w) == 0);
    assert(s->composition != old_composition);
    blocked.signaledValue = 1;
    assert(!finish(w).displayed && finish(w).displayed);
    assert(bw_window_redraw(w) == 0);
    BWGPUFrame *pending = s->slots[s->head];
    [pending->commands waitUntilCompleted];
    pending->commands = (id<MTLCommandBuffer>)[BWFailedCommand new];
    assert(bw_window_complete(w).kind == -1);
    assert(strstr(bw_window_error(), "test GPU failure"));
    assert(bw_window_ready(w) == -1 && bw_window_complete(w).kind == -1);
    s->gpu_failed = NO;
    assert(bw_window_redraw(w) == 0); pending = s->slots[s->head];
    [pending->commands waitUntilCompleted];
    YugoTrapRecord trap = {.state=1,.site=video_trap_site_count};
    memcpy(pending->trap.contents, &trap, sizeof trap);
    assert(bw_window_complete(w).kind == -1 && strstr(bw_window_error(), "Yugo GPU trap"));
    bw_window_close(w);
    id<MTLCommandBuffer> last;
    __weak BWWindowState *released;
    @autoreleasepool {
        w = bw_renderer_open(8, 8); assert(w); s = state(w); s->asynchronous = YES;
        blocked = gate(s); assert(bw_window_redraw(w) == 0);
        last = s->slots[s->head]->commands;
        released = s; s = nil;
        start = CACurrentMediaTime(); bw_window_close(w); bounded(start);
    }
    assert(!released);
    blocked.signaledValue = 1; [last waitUntilCompleted];
    assert(last.status == MTLCommandBufferStatusCompleted);
    puts("PASS asynchronous Metal slots, copies, masks, profiling, pixel readback, invalidation, redraw, resize, failure and nonblocking close");
    return 0;
} }
