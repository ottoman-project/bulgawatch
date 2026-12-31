#import <AppKit/AppKit.h>
#import <Metal/Metal.h>
#import <CoreVideo/CoreVideo.h>
#import <QuartzCore/CAMetalLayer.h>
#import <QuartzCore/CAEDRMetadata.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include "window.h"
#include "render_profile.h"
#include "blue_noise.h"
#include "video_plane.h"
#include "video_source.h"
#include "drawable_source.h"
#include "display_feedback.h"
#include "shader_hook.h"

#include "menu_bar.h"

static _Thread_local char error_text[1024];
static int32_t fail(NSString *message) {
    snprintf(error_text, sizeof error_text, "%s", message.UTF8String ?: "Metal operation failed");
    return BW_FAILED;
}
const char *bw_window_error(void) { return error_text; }

@interface BWInputView : NSView {
@public
    __weak BWMenuBar *menu;
}
@end
@implementation BWInputView
static NSArray<NSURL *> *dragged(id<NSDraggingInfo> drag) {
    return [drag.draggingPasteboard readObjectsForClasses:@[NSURL.class]
        options:@{NSPasteboardURLReadingFileURLsOnlyKey: @YES}];
}
- (NSDragOperation)draggingEntered:(id<NSDraggingInfo>)drag {
    return dragged(drag).count ? NSDragOperationCopy : NSDragOperationNone;
}
- (BOOL)performDragOperation:(id<NSDraggingInfo>)drag {
    NSArray<NSURL *> *files = dragged(drag);
    [menu open:files];
    return files.count > 0;
}
- (BOOL)acceptsFirstResponder { return YES; }
- (BOOL)acceptsFirstMouse:(NSEvent *)event { return YES; }
- (void)updateTrackingAreas {
    for (NSTrackingArea *area in self.trackingAreas) [self removeTrackingArea:area];
    [self addTrackingArea:[[NSTrackingArea alloc] initWithRect:NSZeroRect
        options:NSTrackingMouseEnteredAndExited | NSTrackingMouseMoved | NSTrackingActiveAlways | NSTrackingInVisibleRect
        owner:self userInfo:nil]];
    [super updateTrackingAreas];
}
@end

// Only CPU-written resources need separate slots. GPU-only textures are tracked
// resources on one ordered command queue. Every indirect resource is declared
// with useResource and retained by its command buffer until GPU completion.
@interface BWGPUFrame : NSObject {
@public
    id<MTLCommandBuffer> commands;
    id<CAMetalDrawable> drawable;
    id<MTLBuffer> planes[3], trap, hook_traps[BW_MAX_SHADER_HOOKS];
    NSArray<BWShaderHook *> *hook_owners;
    id<MTLBuffer> hdr_readback;
    BOOL hdr_measured;
    uint64_t hdr_generation;
    NSArray<id<MTLResource>> *resources;
    uint64_t epoch;
    double submitted;
    BWPresentation result;
    id<MTLCounterSampleBuffer> profile_buffer;
    BWRenderPassStats profile_pending[BW_RENDER_PROFILE_SLOTS];
    int profile_slots[BW_RENDER_PROFILE_SLOTS];
    NSUInteger profile_pass_count;
    MTLTimestamp profile_cpu_start, profile_gpu_start;
}
@end
@implementation BWGPUFrame
@end

@interface BWWindowState : NSObject <NSWindowDelegate> {
@public
    NSWindow *window;
    CAMetalLayer *layer;
    BWDrawableSource *drawables;
    id<CAMetalDrawable> reserved_drawable;
    CGSize reserved_size;
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLRenderPipelineState> color_pipeline, scale_pipeline, copy_pipeline, subtitle_pipeline, output_pipeline;
    id<MTLRenderPipelineState> filter_pipeline, filter2_pipeline, deband_pipeline, deband_color_pipeline, tone_pipeline, plane_pipeline, pair_pipeline;
    id<MTLRenderPipelineState> hdr_measure_pipeline, hdr_reduce_pipeline, hdr_adapt_pipeline, adaptive_tone_pipeline;
    BWQualityOptions quality;
    id<MTLRenderPipelineState> ewa2_pipeline, ewa_pipeline, sigmoid_pipeline, float_pipeline, percentile_pipeline, bins_pipeline;
    id<MTLComputePipelineState> histogram_pipeline;
    id<MTLBuffer> histogram, compute_input, compute_output;
    BOOL hdr_adaptive, hdr_dirty, hdr_history_valid;
    NSMutableArray<id<MTLTexture>> *hdr_levels;
    id<MTLTexture> hdr_bins;
    id<MTLTexture> hdr_history[2];
    int hdr_index;
    uint64_t hdr_generation;
    double hdr_previous_pts;
    float hdr_reported_peak;
    video_Main_ToneParameters tone;
    int32_t peak_source;
    id<MTLTexture> debanded[3];
    id<MTLTexture> unpacked[3];
    BOOL source_dirty;
    video_Main_video_color_arguments source;
    BOOL deband, color_dirty, inverse_sigmoid;
    id<MTLBuffer> filter_weights;
    int32_t weight_count;
    id<MTLBuffer> overlay_masks;
    NSMutableData *overlay_arguments;
    NSUInteger overlay_count;
    id<MTLBuffer> planes[3];
    BOOL pairs;
    CVMetalTextureCacheRef surfaces;
    id<MTLBuffer> trap;
    id<MTLTexture> linear, composition, processed;
    NSMutableData *render_plan;
    NSMutableArray<id<MTLTexture>> *render_textures;
    BOOL video_dirty;
    NSMutableArray<BWShaderHook *> *hooks;
    BOOL hooks_enabled;
    id<MTLRenderPipelineState> lut_pipeline;
    id<MTLTexture> lut_table, lut_output;
    video_Main_LutParameters lut_parameters;
    BOOL lut_enabled;
    BWShaderReload *shader_reload;
    NSMutableArray<id<MTLTexture>> *hook_textures;
    double source_pts;
    uint32_t source_frame;
    BWRenderStats render_stats;
    BOOL profile_requested;
    const char *profile_reason;
    BWRenderPassStats profile_stats[BW_RENDER_PROFILE_SLOTS];
    BWGPUFrame *slots[2], *current;
    BWDisplayFeedback *feedback;
    NSUInteger frame_limit;
    NSUInteger head, pending;
    uint64_t epoch;
    BWPresentation frame_timing;
    BOOL gpu_failed, asynchronous;
    char gpu_error[1024];
    id<MTLTexture> offscreen;
    int32_t scaler;
    int32_t dither;
    id<MTLBuffer> blue_noise;
    id<MTLRenderPipelineState> blue_pipeline;
    double aspect;
    BOOL closed, cancel_pointer, pointer_down, needs_redraw, leaving_fullscreen;
    id<NSObject> awake;
    BWWindowMetrics last_metrics;
    id<MTLRenderPipelineState> osd_pipeline, osd_text_pipeline;
    id<MTLBuffer> osd_masks, label_masks;
    NSMutableData *osd_arguments, *osd_shapes, *notice_shapes, *label_arguments;
    NSUInteger osd_count, label_count;
    float osd_opacity, osd_text_opacity;
    int64_t subtitle_delay;
    NSString *name;
    dispatch_queue_t writer;
    BOOL capturing;
    id<MTLTexture> usual_target;
    BWMenuBar *menu;
    BWTick tick;
    void *tick_context;
    BOOL ticking;
    NSTimer *ticker;
}
@end
@implementation BWWindowState
- (void)windowDidResignKey:(NSNotification *)notification { cancel_pointer = YES; }
- (void)windowDidExpose:(NSNotification *)notification { needs_redraw = YES; }
- (void)windowDidDeminiaturize:(NSNotification *)notification { needs_redraw = YES; }
- (void)windowWillClose:(NSNotification *)notification { closed = YES; }
- (void)windowWillExitFullScreen:(NSNotification *)notification { leaving_fullscreen = YES; }
- (void)windowDidExitFullScreen:(NSNotification *)notification { leaving_fullscreen = NO; }
- (void)windowDidFailToExitFullScreen:(NSWindow *)failed { leaving_fullscreen = NO; }
@end

static BWWindowState *state(BWWindow *handle) { return (__bridge BWWindowState *)(void *)handle; }
static void reset_hdr(BWWindowState *s) {
    s->hdr_history_valid = NO; s->hdr_reported_peak = 0; ++s->hdr_generation;
}
static NSString *base_title(BWWindowState *s) {
    return s->name.length ? [s->name stringByAppendingString:@" - BulgaWatch"] : @"BulgaWatch";
}
static void playback_title(BWWindowState *s) {
    NSMutableString *title = [base_title(s) mutableCopy];
    if (s->subtitle_delay)
        [title appendFormat:@"  ·  Subtitles %+.3f s", s->subtitle_delay / 1000.0];
    s->window.title = title;
}
static id<MTLFunction> function(id<MTLLibrary> library, uint32_t index, NSError **error) {
    MTLFunctionConstantValues *constants = [MTLFunctionConstantValues new];
    bool traps = true;
    [constants setConstantValue:&traps type:MTLDataTypeBool atIndex:YUGO_TRAPS_CONSTANT];
    return [library newFunctionWithName:@(video_entries[index].symbol) constantValues:constants error:error];
}
static id<MTLRenderPipelineState> pipeline(BWWindowState *s, id<MTLLibrary> library,
                                          uint32_t fragment, MTLPixelFormat format, NSError **error) {
    MTLRenderPipelineDescriptor *p = [MTLRenderPipelineDescriptor new];
    uint32_t vertex = fragment == video_Main_osd_color ? video_Main_osd_corner :
        (fragment == video_Main_subtitle_color || fragment == video_Main_osd_text_color) ?
        video_Main_subtitle_corner : video_Main_video_corner;
    p.vertexFunction = function(library, vertex, error);
    if (!p.vertexFunction) return nil;
    p.fragmentFunction = function(library, fragment, error);
    if (!p.fragmentFunction) return nil;
    p.colorAttachments[0].pixelFormat = format;
    if (fragment == video_Main_subtitle_color || fragment == video_Main_osd_color || fragment == video_Main_osd_text_color) {
        p.colorAttachments[0].blendingEnabled = YES;
        p.colorAttachments[0].sourceRGBBlendFactor = MTLBlendFactorSourceAlpha;
        p.colorAttachments[0].destinationRGBBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
        p.colorAttachments[0].sourceAlphaBlendFactor = MTLBlendFactorOne;
        p.colorAttachments[0].destinationAlphaBlendFactor = MTLBlendFactorOneMinusSourceAlpha;
    }
    return [s->device newRenderPipelineStateWithDescriptor:p error:error];
}
static BWWindow *open_renderer(int32_t width, int32_t height) {
    @autoreleasepool {
        if (![NSThread isMainThread]) { fail(@"Window must be opened on the main thread"); return NULL; }
        if (!width) {
            [NSApplication sharedApplication];
            [NSApp setActivationPolicy:NSApplicationActivationPolicyRegular];
        }
        BWWindowState *s = [BWWindowState new];
        s->hooks_enabled = YES; s->hooks = [NSMutableArray array]; s->hook_textures = [NSMutableArray array];
        s->feedback = [BWDisplayFeedback new]; s->frame_limit = 2;
        s->device = MTLCreateSystemDefaultDevice();
        if (!s->device) { fail(@"No Metal device"); return NULL; }
        s->queue = [s->device newCommandQueue];
        MTLCompileOptions *options = [MTLCompileOptions new];
        options.languageVersion = MTLLanguageVersion3_1;
        if (@available(macOS 15.0, *)) options.mathMode = MTLMathModeSafe;
        else {
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
            options.fastMathEnabled = NO;
#pragma clang diagnostic pop
        }
        NSError *error = nil;
        id<MTLLibrary> library = [s->device newLibraryWithSource:@(bulga_video_source) options:options error:&error];
        if (!library) { fail(error.localizedDescription); return NULL; }
        s->color_pipeline = pipeline(s, library, video_Main_video_color_direct, MTLPixelFormatRGBA16Float, &error);
        s->plane_pipeline = pipeline(s, library, video_Main_video_plane, MTLPixelFormatR32Float, &error);
        s->pair_pipeline = pipeline(s, library, video_Main_video_pair_plane, MTLPixelFormatR32Float, &error);
        s->scale_pipeline = pipeline(s, library, video_Main_video_scale, MTLPixelFormatRGBA16Float, &error);
        s->copy_pipeline = pipeline(s, library, video_Main_video_copy, MTLPixelFormatRGBA16Float, &error);
        s->subtitle_pipeline = pipeline(s, library, video_Main_subtitle_color, MTLPixelFormatRGBA16Float, &error);
        s->filter_pipeline = pipeline(s, library, video_Main_video_filter, MTLPixelFormatRGBA16Float, &error);
        s->filter2_pipeline = pipeline(s, library, video_Main_video_filter2, MTLPixelFormatRGBA16Float, &error);
        s->output_pipeline = pipeline(s, library, video_Main_video_output, MTLPixelFormatBGRA8Unorm, &error);
        s->osd_pipeline = pipeline(s, library, video_Main_osd_color, MTLPixelFormatRGBA16Float, &error);
        s->osd_text_pipeline = pipeline(s, library, video_Main_osd_text_color, MTLPixelFormatRGBA16Float, &error);
        s->deband_pipeline = pipeline(s, library, video_Main_video_deband_plane, MTLPixelFormatR32Float, &error);
        s->deband_color_pipeline = pipeline(s, library, video_Main_video_color_debanded, MTLPixelFormatRGBA16Float, &error);
        s->tone_pipeline = pipeline(s, library, video_Main_video_tone, MTLPixelFormatRGBA16Float, &error);
        s->hdr_measure_pipeline = pipeline(s, library, video_Main_hdr_measure, MTLPixelFormatRGBA32Float, &error);
        s->hdr_reduce_pipeline = pipeline(s, library, video_Main_hdr_reduce, MTLPixelFormatRGBA32Float, &error);
        s->hdr_adapt_pipeline = pipeline(s, library, video_Main_hdr_adapt, MTLPixelFormatRGBA32Float, &error);
        s->adaptive_tone_pipeline = pipeline(s, library, video_Main_video_tone_adaptive, MTLPixelFormatRGBA16Float, &error);
        s->lut_pipeline = pipeline(s, library, video_Main_video_lut, MTLPixelFormatRGBA16Float, &error);
        s->quality = (BWQualityOptions){.strength=3, .radius=16, .percentile=100};
        s->ewa2_pipeline = pipeline(s, library, video_Main_video_ewa2, MTLPixelFormatRGBA16Float, &error);
        s->ewa_pipeline = pipeline(s, library, video_Main_video_ewa, MTLPixelFormatRGBA16Float, &error);
        s->sigmoid_pipeline = pipeline(s, library, video_Main_video_sigmoid, MTLPixelFormatRGBA16Float, &error);
        s->float_pipeline = pipeline(s, library, video_Main_video_output_float, MTLPixelFormatRGBA16Float, &error);
        s->percentile_pipeline = pipeline(s, library, video_Main_hdr_percentile, MTLPixelFormatRGBA32Float, &error);
        s->bins_pipeline = pipeline(s, library, video_Main_hdr_bins, MTLPixelFormatRGBA16Unorm, &error);
        id<MTLFunction> histogram = function(library, video_Main_hdr_histogram, &error);
        if (histogram) s->histogram_pipeline = [s->device newComputePipelineStateWithFunction:histogram error:&error];
        if (!s->ewa2_pipeline || !s->ewa_pipeline || !s->sigmoid_pipeline || !s->float_pipeline ||
            !s->percentile_pipeline || !s->bins_pipeline || !s->histogram_pipeline) {
            fail(error.localizedDescription ?: @"Could not initialize quality shaders"); return NULL;
        }
        s->tone.peak = 1000.0f;
        s->blue_pipeline = pipeline(s, library, video_Main_video_output_blue, MTLPixelFormatBGRA8Unorm, &error);
        s->blue_noise = [s->device newBufferWithBytes:bw_blue_noise length:sizeof bw_blue_noise options:MTLResourceStorageModeShared];
        s->dither = 1;
        for (int i = 0; i < 2; ++i) {
            s->slots[i] = [BWGPUFrame new];
            s->slots[i]->trap = [s->device newBufferWithLength:sizeof(YugoTrapRecord) options:MTLResourceStorageModeShared];
            if (!s->slots[i]->trap) { fail(@"GPU trap allocation failed"); return NULL; }
        }
        s->current = s->slots[0]; s->trap = s->current->trap; s->asynchronous = !width;
        if (!s->lut_pipeline || !s->hdr_measure_pipeline || !s->hdr_reduce_pipeline || !s->hdr_adapt_pipeline || !s->adaptive_tone_pipeline || !s->queue || !s->plane_pipeline || !s->color_pipeline || !s->scale_pipeline || !s->copy_pipeline || !s->subtitle_pipeline ||
            !s->osd_pipeline || !s->osd_text_pipeline || !s->filter_pipeline || !s->filter2_pipeline || !s->tone_pipeline || !s->blue_pipeline || !s->blue_noise || !s->deband_pipeline || !s->deband_color_pipeline || !s->output_pipeline || !s->trap) {
            fail(error.localizedDescription ?: @"Could not allocate renderer"); return NULL;
        }
        if (width) {
            MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
                width:width height:height mipmapped:NO];
            d.usage = MTLTextureUsageRenderTarget;
            d.storageMode = MTLStorageModePrivate;
            s->offscreen = [s->device newTextureWithDescriptor:d];
            if (!s->offscreen) { fail(@"Offscreen target allocation failed"); return NULL; }
            return (BWWindow *)(__bridge_retained void *)s;
        }
        s->window = [[NSWindow alloc] initWithContentRect:NSMakeRect(0, 0, 960, 540)
            styleMask:NSWindowStyleMaskTitled | NSWindowStyleMaskClosable | NSWindowStyleMaskMiniaturizable |
                      NSWindowStyleMaskResizable backing:NSBackingStoreBuffered defer:NO];
        s->window.releasedWhenClosed = NO;
        s->window.appearance = [NSAppearance appearanceNamed:NSAppearanceNameDarkAqua];
        s->window.backgroundColor = NSColor.blackColor;
        s->window.delegate = s;
        s->window.contentView = [[BWInputView alloc] initWithFrame:s->window.contentView.bounds];
        s->window.acceptsMouseMovedEvents = YES;
        [s->window makeFirstResponder:s->window.contentView];
        playback_title(s);
        s->menu = [BWMenuBar new];
        s->menu->window = s->window;
        ((BWInputView *)s->window.contentView)->menu = s->menu;
        [s->window.contentView registerForDraggedTypes:@[NSPasteboardTypeFileURL]];
        [s->menu build];
        s->window.contentMinSize = NSMakeSize(160, 90);
        s->layer = [CAMetalLayer layer];
        s->drawables = [BWDrawableSource new];
        s->layer.device = s->device;
        // The Yugo output shader already encodes sRGB; do not encode again on store.
        s->layer.pixelFormat = MTLPixelFormatBGRA8Unorm;
        s->layer.framebufferOnly = YES;
        s->layer.displaySyncEnabled = YES;
        CGColorSpaceRef color = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
        s->layer.colorspace = color;
        CGColorSpaceRelease(color);
        s->window.contentView.wantsLayer = YES;
        s->window.contentView.layer = s->layer;
        [s->window center];
        [s->window makeKeyAndOrderFront:nil];
        [NSApp finishLaunching];
        [NSApp activateIgnoringOtherApps:YES];
        return (BWWindow *)(__bridge_retained void *)s;
    }
}
BWWindow *bw_window_open(void) { return open_renderer(0, 0); }
BWWindow *bw_renderer_open(int32_t width, int32_t height) {
    if (width < 1 || height < 1 || width > 16384 || height > 16384) { fail(@"Invalid offscreen size"); return NULL; }
    return open_renderer(width, height);
}
int32_t bw_window_shader(BWWindow *handle, const char *path, float p0, float p1, float p2, float p3) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (s->shader_reload || s->pending || s->linear || s->hooks.count >= BW_MAX_SHADER_HOOKS ||
            !isfinite(p0) || !isfinite(p1) || !isfinite(p2) || !isfinite(p3)) return fail(@"Shader hooks must be configured before playback (maximum eight)");
        NSString *message = nil;
        BWShaderHook *hook = bw_load_shader(s->device, path, p0, p1, p2, p3, &message);
        if (!hook) return fail(message);
        [s->hooks addObject:hook]; return 0;
    }
}
int32_t bw_window_lut(BWWindow *handle, const float *rgba, int32_t size, video_Main_LutParameters p) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (!s || !rgba || size < 2 || size > 65 || p.linear > 1 || !isfinite(p.strength) || p.strength < 0 || p.strength > 1 ||
            !isfinite(p.red_min) || !isfinite(p.green_min) || !isfinite(p.blue_min) ||
            !isfinite(p.red_scale) || !isfinite(p.green_scale) || !isfinite(p.blue_scale) ||
            p.red_scale <= 0 || p.green_scale <= 0 || p.blue_scale <= 0) return fail(@"Invalid LUT parameters");
        for (size_t i = 0; i < (size_t)size * size * size * 4; ++i)
            if (!isfinite(rgba[i]) || fabsf(rgba[i]) > 1e37f) return fail(@"Invalid LUT table value");
        MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA32Float
            width:size height:size * size mipmapped:NO];
        d.usage = MTLTextureUsageShaderRead; d.storageMode = MTLStorageModeShared;
        id<MTLTexture> table = [s->device newTextureWithDescriptor:d];
        if (!table) return fail(@"LUT atlas allocation failed");
        [table replaceRegion:MTLRegionMake2D(0, 0, size, size * size) mipmapLevel:0 withBytes:rgba bytesPerRow:size * 16];
        s->lut_table = table; s->lut_parameters = p; s->lut_enabled = YES; s->video_dirty = YES;
        return 0;
    }
}
int32_t bw_window_lut_settings(BWWindow *handle, int32_t enabled, float strength) {
    BWWindowState *s = state(handle);
    if (!s || !s->lut_table || (enabled != 0 && enabled != 1) || !isfinite(strength) || strength < 0 || strength > 1)
        return fail(@"Invalid LUT setting");
    if (s->lut_enabled != (BOOL)enabled || s->lut_parameters.strength != strength) {
        s->lut_enabled = enabled; s->lut_parameters.strength = strength; s->video_dirty = YES;
    }
    return 0;
}
static BOOL lut_active(BWWindowState *s) { return s->lut_table && s->lut_enabled && s->lut_parameters.strength > 0; }
int32_t bw_window_shader_toggle(BWWindow *handle) {
    BWWindowState *s = state(handle);
    if (!s->hooks.count) return 0;
    s->hooks_enabled = !s->hooks_enabled; s->video_dirty = YES;
    return s->hooks_enabled ? 1 : 2;
}
int32_t bw_window_shader_reload(BWWindow *handle) {
    BWWindowState *s = state(handle);
    if (!s->hooks.count) return 0;
    if (s->shader_reload) return 2;
    s->shader_reload = bw_reload_shaders(s->device, [s->hooks copy]);
    return 1;
}
int32_t bw_window_shader_poll(BWWindow *handle) {
    BWWindowState *s = state(handle);
    BWShaderReload *job = s->shader_reload;
    if (!job) return 0;
    @autoreleasepool {
        [job->lock lock];
        BOOL finished = job->finished;
        NSArray<BWShaderHook *> *replacement = job->replacement;
        NSString *message = job->error;
        [job->lock unlock];
        if (!finished) return 0;
        s->shader_reload = nil;
        if (message) return fail(message);
        s->hooks = [replacement mutableCopy]; s->video_dirty = YES;
        return 1;
    }
}
void bw_window_reset_render_stats(BWWindow *handle) {
    BWWindowState *s = state(handle);
    if (s->pending || [s->feedback snapshot].requests) return;
    s->render_stats = (BWRenderStats){0};
    [s->drawables resetStats];
    memset(s->profile_stats, 0, sizeof s->profile_stats);
}
int32_t bw_window_profile(BWWindow *handle, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail(@"Invalid profiling mode");
    BWWindowState *s = state(handle);
    if (s->pending) return fail(@"Cannot change profiling with commands outstanding");
    s->profile_requested = enabled != 0;
    for (int i = 0; i < 2; ++i) s->slots[i]->profile_buffer = nil;
    s->current->profile_pass_count = 0;
    memset(s->profile_stats, 0, sizeof s->profile_stats);
    s->profile_reason = "disabled";
    if (!enabled) return 0;
    s->profile_reason = "stage counter sampling unsupported";
    if (![s->device supportsCounterSampling:MTLCounterSamplingPointAtStageBoundary]) return 0;
    id<MTLCounterSet> timestamps = nil;
    for (id<MTLCounterSet> set in s->device.counterSets) {
        if ([set.name isEqualToString:MTLCommonCounterSetTimestamp]) {
            for (id<MTLCounter> counter in set.counters)
                if ([counter.name isEqualToString:MTLCommonCounterTimestamp]) timestamps = set;
        }
    }
    s->profile_reason = "timestamp counter set unavailable";
    if (!timestamps) return 0;
    MTLCounterSampleBufferDescriptor *descriptor = [MTLCounterSampleBufferDescriptor new];
    descriptor.counterSet = timestamps;
    descriptor.storageMode = MTLStorageModeShared;
    descriptor.sampleCount = 4 * BW_RENDER_PROFILE_SLOTS;
    descriptor.label = @"BulgaWatch per-pass timestamps";
    NSError *error = nil;
    for (int i = 0; i < 2; ++i) {
        s->slots[i]->profile_buffer = [s->device newCounterSampleBufferWithDescriptor:descriptor error:&error];
        if (!s->slots[i]->profile_buffer) {
            for (int j = 0; j < 2; ++j) s->slots[j]->profile_buffer = nil;
            break;
        }
    }
    s->profile_reason = s->current->profile_buffer ? "available" : "counter sample buffer allocation failed";
    return s->current->profile_buffer ? 1 : 0;
}
const char *bw_window_profile_reason(BWWindow *handle) { return state(handle)->profile_reason ?: "disabled"; }
BWRenderPassStats bw_window_pass_stats(BWWindow *handle, int32_t slot) {
    if (slot < 0 || slot >= BW_RENDER_PROFILE_SLOTS) return (BWRenderPassStats){0};
    return state(handle)->profile_stats[slot];
}
int32_t bw_window_quality(BWWindow *handle, BWQualityOptions q) {
    BWWindowState *s = state(handle);
    if (!s || s->linear || s->composition || s->pending || s->reserved_drawable ||
        !isfinite(q.strength) || q.strength < 0 || q.strength > 100 ||
        !isfinite(q.grain) || q.grain < 0 || q.grain > 100 || q.radius < 1 || q.radius > 64 ||
        q.cubic < 0 || q.cubic > 1 || q.output < 0 || q.output > 2 ||
        !isfinite(q.percentile) || q.percentile < 1 || q.percentile > 100)
        return fail(@"Invalid renderer quality settings or rendering already started");
    if (q.output != s->quality.output) {
        MTLPixelFormat format = q.output ? MTLPixelFormatRGBA16Float : MTLPixelFormatBGRA8Unorm;
        if (s->offscreen) {
            MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:format
                width:s->offscreen.width height:s->offscreen.height mipmapped:NO];
            d.usage = MTLTextureUsageRenderTarget; d.storageMode = MTLStorageModePrivate;
            id<MTLTexture> surface = [s->device newTextureWithDescriptor:d];
            if (!surface) return fail(@"Could not allocate output surface");
            s->offscreen = surface;
        } else {
            CGColorSpaceRef space = CGColorSpaceCreateWithName(q.output ? kCGColorSpaceExtendedLinearSRGB : kCGColorSpaceSRGB);
            if (!space) return fail(@"Could not configure output color space");
            [s->drawables invalidate];
            s->layer.pixelFormat = format;
            s->layer.colorspace = space;
            s->layer.wantsExtendedDynamicRangeContent = q.output == 2;
            s->layer.EDRMetadata = q.output == 2 ? [CAEDRMetadata HDR10MetadataWithDisplayInfo:nil
                contentInfo:nil opticalOutputScale:100.0f] : nil;
            CGColorSpaceRelease(space);
        }
    }
    s->quality = q;
    return 0;
}
int32_t bw_window_scaler(BWWindow *handle, int32_t mode) {
    if (mode < 0 || mode > 2) return fail(@"Unknown video scaler");
    state(handle)->scaler = mode;
    return 0;
}
int32_t bw_window_dither(BWWindow *handle, int32_t mode) {
    if (mode < 0 || mode > 2) return fail(@"Unknown output dither mode");
    state(handle)->dither = mode;
    return 0;
}
void bw_window_loading(BWWindow *handle, int32_t stage) {
    @autoreleasepool {
        if (!stage) {
            playback_title(state(handle));
            return;
        }
        NSString *action = stage == 1 ? @"Opening media" : stage == 2 ? @"Loading subtitles" :
            stage == 4 ? @"Buffering" : @"Preparing subtitles";
        state(handle)->window.title = [NSString stringWithFormat:@"%@  ·  %@…", base_title(state(handle)), action];
    }
}
void bw_window_close(BWWindow *handle) {
    if (!handle) return;
    @autoreleasepool {
        bw_window_keep_awake(handle, 0);
        BWWindowState *s = (__bridge_transfer BWWindowState *)(void *)handle;
        // No wait on quit. Retained-reference command buffers keep resources
        // alive until completion; no completion block retains the window.
        ++s->epoch; s->reserved_drawable = nil;
        [s->feedback close];
        [s->drawables close];
        [s->ticker invalidate]; s->ticker = nil; s->tick = NULL;
        [s->menu close];
        if (s->writer) dispatch_sync(s->writer, ^{});
        if (s->menu) NSApp.mainMenu = [NSMenu new];
        s->window.delegate = nil;
        [s->window close];
        if (s->surfaces) { CFRelease(s->surfaces); s->surfaces = NULL; }
    }
}
static BOOL metrics_changed(BWWindowState *s) {
    BWWindowMetrics metrics = bw_window_metrics((BWWindow *)(__bridge void *)s);
    if (!s->needs_redraw && !memcmp(&metrics, &s->last_metrics, sizeof metrics)) return NO;
    s->needs_redraw = NO; s->last_metrics = metrics; s->pointer_down = NO;
    return YES;
}
BWEvent bw_window_poll_event(BWWindow *handle, double timeout) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (s->closed) return (BWEvent){BW_EVENT_QUIT, 0, 0};
        if (s->cancel_pointer) {
            s->cancel_pointer = NO; s->pointer_down = NO;
            return (BWEvent){BW_EVENT_POINTER_CANCEL, 0, 0};
        }
        if (metrics_changed(s)) return (BWEvent){BW_EVENT_METRICS, 0, 0};
        BWEvent chosen;
        if ([s->menu take:&chosen]) return chosen;
        if (s->pending) timeout = fmin(timeout, .002);
        NSDate *deadline = [NSDate dateWithTimeIntervalSinceNow:fmax(0, fmin(timeout, 0.05))];
        for (;;) {
            NSEvent *event = [NSApp nextEventMatchingMask:NSEventMaskAny untilDate:deadline
                                                 inMode:NSDefaultRunLoopMode dequeue:YES];
            if (!event) break;
            deadline = [NSDate distantPast];
            BOOL command = (event.modifierFlags & NSEventModifierFlagCommand) != 0;
            if (event.window == s->window && event.type == NSEventTypeKeyDown && command) {
                if (event.modifierFlags & NSEventModifierFlagControl && !event.isARepeat &&
                    [event.charactersIgnoringModifiers.lowercaseString isEqualToString:@"f"])
                    return (BWEvent){BW_EVENT_FULLSCREEN, 0, 0};
                // Without this, a shortcut that no item has would beep.
                [NSApp.mainMenu performKeyEquivalent:event];
                continue;
            }
            if (event.window == s->window && event.type == NSEventTypeKeyDown) {
                NSString *key = event.charactersIgnoringModifiers.lowercaseString;
                if ([key isEqualToString:@"q"]) return (BWEvent){BW_EVENT_QUIT, 0, 0};
                if (event.keyCode == 53) {
                    // One press leaves fullscreen. Holding it, or pressing again
                    // during the transition, must not also quit.
                    if (event.isARepeat || s->leaving_fullscreen) continue;
                    BOOL fullscreen = (s->window.styleMask & NSWindowStyleMaskFullScreen) != 0;
                    return (BWEvent){fullscreen ? BW_EVENT_FULLSCREEN : BW_EVENT_QUIT, 0, 0};
                }
                if ([key isEqualToString:@" "]) return (BWEvent){BW_EVENT_PAUSE, 0, 0};
                if (event.keyCode == 123 || event.keyCode == 124) {
                    double sign = event.keyCode == 123 ? -1 : 1;
                    if (event.modifierFlags & NSEventModifierFlagOption) return (BWEvent){BW_EVENT_SKIP, 60 * sign, 0};
                    if (event.modifierFlags & NSEventModifierFlagShift) return (BWEvent){BW_EVENT_SKIP, 30 * sign, 0};
                    return (BWEvent){event.keyCode == 123 ? BW_EVENT_BACK : BW_EVENT_FORWARD, 0, 0};
                }
                if (event.keyCode == 126) return (BWEvent){BW_EVENT_VOLUME_UP, 0, 0};
                if (event.keyCode == 125) return (BWEvent){BW_EVENT_VOLUME_DOWN, 0, 0};
                if (!(event.modifierFlags & (NSEventModifierFlagCommand | NSEventModifierFlagControl | NSEventModifierFlagOption))) {
                    BOOL shift = (event.modifierFlags & NSEventModifierFlagShift) != 0;
                    if ([key isEqualToString:@"e"]) return (BWEvent){shift ? BW_EVENT_FRAME_BACK : BW_EVENT_FRAME_NEXT, 0, 0};
                    if ([key isEqualToString:@"b"] && !event.isARepeat) return (BWEvent){BW_EVENT_LOOP, 0, 0};
                    if ([key isEqualToString:@"g"] && !event.isARepeat) { [s->menu go:nil]; continue; }
                    if ([key isEqualToString:@"="] || [key isEqualToString:@"+"]) return (BWEvent){BW_EVENT_SUB_LARGER, 0, 0};
                    if ([key isEqualToString:@"-"] || [key isEqualToString:@"_"]) return (BWEvent){BW_EVENT_SUB_SMALLER, 0, 0};
                    if ([key isEqualToString:@"u"]) return (BWEvent){BW_EVENT_SUB_UP, 0, 0};
                    if ([key isEqualToString:@"j"]) return (BWEvent){BW_EVENT_SUB_DOWN, 0, 0};
                    if ([key isEqualToString:@"0"]) return (BWEvent){BW_EVENT_SUB_STYLE_RESET, 0, 0};
                    if ([key isEqualToString:@"c"] && !event.isARepeat)
                        return (BWEvent){shift ? BW_EVENT_SCREENSHOT_PLAIN : BW_EVENT_SCREENSHOT, 0, 0};
                    if (shift && [key isEqualToString:@"z"]) return (BWEvent){BW_EVENT_AUDIO_EARLIER, 0, 0};
                    if (shift && [key isEqualToString:@"x"]) return (BWEvent){BW_EVENT_AUDIO_LATER, 0, 0};
                    if (shift && [key isEqualToString:@"r"]) return (BWEvent){BW_EVENT_AUDIO_RESET, 0, 0};
                    if (event.keyCode == 51 && !event.isARepeat) return (BWEvent){BW_EVENT_RESTART, 0, 0};
                    if ([key isEqualToString:@"n"] && !event.isARepeat)
                        return (BWEvent){event.modifierFlags & NSEventModifierFlagShift ? BW_EVENT_PREVIOUS : BW_EVENT_NEXT, 0, 0};
                    if ([key isEqualToString:@"s"] && !event.isARepeat) return (BWEvent){BW_EVENT_SUBTITLE_TRACK, 0, 0};
                    if ([key isEqualToString:@"a"] && !event.isARepeat) return (BWEvent){BW_EVENT_AUDIO_TRACK, 0, 0};
                    if ([key isEqualToString:@"l"] && !event.isARepeat) return (BWEvent){BW_EVENT_LUT_TOGGLE, 0, 0};
                    if ([key isEqualToString:@","]) return (BWEvent){BW_EVENT_LUT_DOWN, 0, 0};
                    if ([key isEqualToString:@"."]) return (BWEvent){BW_EVENT_LUT_UP, 0, 0};
                }
                if ([key isEqualToString:@"m"]) return (BWEvent){BW_EVENT_MUTE, 0, 0};
                if ([key isEqualToString:@"v"]) return (BWEvent){BW_EVENT_SUBTITLES, 0, 0};
                if ([key isEqualToString:@"z"]) return (BWEvent){BW_EVENT_SUB_EARLIER, 0, 0};
                if ([key isEqualToString:@"x"]) return (BWEvent){BW_EVENT_SUB_LATER, 0, 0};
                if ([key isEqualToString:@"r"]) return (BWEvent){BW_EVENT_SUB_RESET, 0, 0};
                if ([key isEqualToString:@"["]) return (BWEvent){BW_EVENT_SPEED_DOWN, 0, 0};
                if ([key isEqualToString:@"]"]) return (BWEvent){BW_EVENT_SPEED_UP, 0, 0};
                if ([key isEqualToString:@"\\"]) return (BWEvent){BW_EVENT_SPEED_RESET, 0, 0};
                if ([key isEqualToString:@"p"]) return (BWEvent){BW_EVENT_PITCH, 0, 0};
                if ([key isEqualToString:@"h"] && !(event.modifierFlags & (NSEventModifierFlagCommand | NSEventModifierFlagControl | NSEventModifierFlagOption))) {
                    if (event.isARepeat) continue;
                    return (BWEvent){event.modifierFlags & NSEventModifierFlagShift ? BW_EVENT_SHADER_RELOAD : BW_EVENT_SHADER_TOGGLE, 0, 0};
                }
                if ([key isEqualToString:@"d"]) return (BWEvent){BW_EVENT_DEBAND, 0, 0};
                if ([key isEqualToString:@"o"]) return (BWEvent){BW_EVENT_OSD, 0, 0};
                if ([key isEqualToString:@"f"]) return (BWEvent){BW_EVENT_FULLSCREEN, 0, 0};
            }
            if (event.window == s->window) {
                NSPoint point = [s->window.contentView convertPoint:event.locationInWindow fromView:nil];
                BOOL inside = NSPointInRect(point, s->window.contentView.bounds);
                int kind = BW_EVENT_NONE;
                switch (event.type) {
                case NSEventTypeMouseMoved: case NSEventTypeMouseEntered: kind = BW_EVENT_POINTER_MOVE; break;
                case NSEventTypeLeftMouseDown:
                    if (inside) {
                        [s->window makeKeyAndOrderFront:nil];
                        kind = BW_EVENT_POINTER_DOWN; s->pointer_down = YES;
                    }
                    break;
                case NSEventTypeLeftMouseDragged: if (s->pointer_down) kind = BW_EVENT_POINTER_DRAG; break;
                case NSEventTypeLeftMouseUp: if (s->pointer_down) kind = BW_EVENT_POINTER_UP; s->pointer_down = NO; break;
                case NSEventTypeMouseExited: kind = BW_EVENT_POINTER_LEAVE; break;
                default: break;
                }
                if (kind) {
                    return (BWEvent){kind, point.x, s->window.contentView.bounds.size.height - point.y};
                }
            }
            [NSApp sendEvent:event];
        }
        [NSApp updateWindows];
        return (BWEvent){s->closed ? BW_EVENT_QUIT : BW_EVENT_NONE, 0, 0};
    }
}
int32_t bw_window_poll(BWWindow *handle, double timeout) { return bw_window_poll_event(handle, timeout).kind; }
BWWindowMetrics bw_window_metrics(BWWindow *handle) {
    BWWindowState *s = state(handle);
    CGSize points = s->window.contentView.bounds.size;
    CGSize pixels = [s->window.contentView convertSizeToBacking:s->window.contentView.bounds.size];
    BWWindowMetrics result = {0};
    result.width = points.width; result.height = points.height; result.scale = s->window.backingScaleFactor;
    result.pixel_width = (int32_t)pixels.width; result.pixel_height = (int32_t)pixels.height;
    return result;
}
int32_t bw_window_fullscreen(BWWindow *handle) {
    NSWindow *window = state(handle)->window;
    int32_t requested = !(window.styleMask & NSWindowStyleMaskFullScreen);
    [window toggleFullScreen:nil];
    return requested;
}
void bw_window_keep_awake(BWWindow *handle, int32_t active) {
    BWWindowState *s = state(handle);
    BOOL wanted = active && !s->window.miniaturized;
    if (wanted == (s->awake != nil)) return;
    @autoreleasepool {
        if (wanted) {
            s->awake = [NSProcessInfo.processInfo beginActivityWithOptions:
                NSActivityIdleDisplaySleepDisabled | NSActivityIdleSystemSleepDisabled reason:@"Playing video"];
        } else {
            [NSProcessInfo.processInfo endActivity:s->awake];
            s->awake = nil;
        }
    }
}
void bw_window_hide_pointer(BWWindow *handle) {
    @autoreleasepool {
        NSWindow *window = state(handle)->window;
        if (!NSApp.active || !window.keyWindow) return;
        NSPoint screen = NSEvent.mouseLocation;
        NSPoint point = [window.contentView convertPoint:[window convertPointFromScreen:screen] fromView:nil];
        if (!NSPointInRect(point, window.contentView.bounds)) return;
        if ([NSWindow windowNumberAtPoint:screen belowWindowWithWindowNumber:0] != window.windowNumber) return;
        [NSCursor setHiddenUntilMouseMoves:YES];
    }
}

void bw_window_subtitle_delay(BWWindow *handle, int64_t milliseconds) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        s->subtitle_delay = milliseconds;
        playback_title(s);
    }
}
void bw_window_menu(BWWindow *handle, BWMenuState shown) {
    BWWindowState *s = state(handle);
    if (!s->menu) return;
    @autoreleasepool {
        shown.effects = !s->hooks.count ? 0 : s->hooks_enabled ? 1 : 2;
        shown.fullscreen = (s->window.styleMask & NSWindowStyleMaskFullScreen) != 0;
        [s->menu apply:shown];
    }
}
void bw_window_menu_track(BWWindow *handle, int32_t position, int32_t index, const char *label) {
    @autoreleasepool {
        [state(handle)->menu track:position index:index label:[NSString stringWithUTF8String:label] ?: @"Track"];
    }
}
void bw_window_recent(BWWindow *handle, int32_t index, const char *path, int32_t percent) {
    @autoreleasepool { [state(handle)->menu recent:index path:path percent:percent]; }
}
const char *bw_window_opened(BWWindow *handle, int32_t index) {
    NSArray<NSURL *> *files = state(handle)->menu->opened;
    return index >= 0 && (NSUInteger)index < files.count ? files[(NSUInteger)index].fileSystemRepresentation : NULL;
}
void bw_window_ticker(BWWindow *handle, BWTick tick, void *context) {
    BWWindowState *s = state(handle);
    @autoreleasepool {
        [s->ticker invalidate]; s->ticker = nil;
        s->tick = tick; s->tick_context = context;
        if (!tick) return;
        __weak BWWindowState *weak = s;
        s->ticker = [NSTimer timerWithTimeInterval:.004 repeats:YES block:^(NSTimer *timer) {
            BWWindowState *own = weak;
            if (!own || own->ticking || !own->tick) { if (!own) [timer invalidate]; return; }
            own->ticking = YES;
            own->tick(own->tick_context, (BWEvent){metrics_changed(own) ? BW_EVENT_METRICS : BW_EVENT_NONE, 0, 0});
            own->ticking = NO;
        }];
        // Not in the default mode: the ordinary loop drives playback there.
        [NSRunLoop.mainRunLoop addTimer:s->ticker forMode:NSEventTrackingRunLoopMode];
    }
}
void bw_window_name(BWWindow *handle, const char *name) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        s->name = [NSString stringWithUTF8String:name];
        playback_title(s);
    }
}
void bw_window_speed(BWWindow *handle, double speed, int32_t preserve_pitch) {
    (void)handle; (void)speed; (void)preserve_pitch;
}

BWExtent bw_window_extent(BWWindow *handle, double aspect) {
    BWWindowState *s = state(handle);
    CGSize size = s->offscreen ? CGSizeMake(s->offscreen.width, s->offscreen.height) :
        [s->window.contentView convertSizeToBacking:s->window.contentView.bounds.size];
    if (!isfinite(aspect) || aspect <= 0 || size.width < 1 || size.height < 1 ||
        size.width > 16384 || size.height > 16384) return (BWExtent){0, 0};
    double width = size.width, height = width / aspect;
    if (height > size.height) { height = size.height; width = height * aspect; }
    return (BWExtent){(int32_t)fmax(1, floor(width)), (int32_t)fmax(1, floor(height))};
}
static int32_t upload_masks(BWWindowState *s, id<MTLBuffer> __strong *masks,
    NSMutableData *__strong *arguments, NSUInteger *result_count, int max_count, size_t max_bytes, const BWOverlayImage *images, int32_t count,
                          int32_t canvas_width, int32_t canvas_height) {
    @autoreleasepool {
        *result_count = 0;
        if (count == 0) return 0;
        if (count < 0 || count > max_count || !images || canvas_width < 1 || canvas_height < 1 ||
            canvas_width > 16384 || canvas_height > 16384) return fail(@"Invalid overlay canvas");
        size_t total = 0;
        for (int32_t i = 0; i < count; ++i) {
            const BWOverlayImage *p = &images[i];
            if (!p->mask || p->width < 1 || p->height < 1 || p->stride < p->width ||
                p->x < 0 || p->y < 0 || (int64_t)p->x + p->width > canvas_width ||
                (int64_t)p->y + p->height > canvas_height) return fail(@"Invalid overlay bitmap");
            total += (size_t)p->width * p->height;
            if (total > max_bytes) return fail(@"Overlay bitmap limit exceeded");
        }
        BOOL used = NO;
        for (int i = 0; i < 2; ++i)
            if (*masks && s->slots[i]->commands && [s->slots[i]->resources containsObject:*masks]) used = YES;
        if (used || !(*masks) || (*masks).length < total)
            (*masks) = [s->device newBufferWithLength:total options:MTLResourceStorageModeShared];
        if (!(*masks)) return fail(@"Overlay staging allocation failed");
        if (!(*arguments)) (*arguments) = [NSMutableData data];
        (*arguments).length = (NSUInteger)count * sizeof(video_Main_subtitle_color_arguments);
        video_Main_subtitle_color_arguments *args = (*arguments).mutableBytes;
        size_t offset = 0;
        for (int32_t i = 0; i < count; ++i) {
            const BWOverlayImage *p = &images[i];
            size_t bytes = (size_t)p->width * p->height;
            // libass does not guarantee stride padding after the final row.
            for (int32_t row = 0; row < p->height; ++row)
                memcpy((uint8_t *)(*masks).contents + offset + (size_t)row * p->width,
                       p->mask + (size_t)row * p->stride, p->width);
            args[i] = (video_Main_subtitle_color_arguments){
                .mask = {(*masks).gpuAddress + offset, (int64_t)bytes},
                .p = {.width = p->width, .height = p->height, .canvas_width = canvas_width,
                      .canvas_height = canvas_height, .x = p->x, .y = p->y, .color = p->color}};
            offset += bytes;
        }
        *result_count = count;
        return 0;
    }
}

int32_t bw_window_overlay(BWWindow *handle, const BWOverlayImage *images, int32_t count, int32_t width, int32_t height) {
    BWWindowState *s = state(handle);
    return upload_masks(s, &s->overlay_masks, &s->overlay_arguments, &s->overlay_count, 4096, 64*1024*1024, images, count, width, height);
}
int32_t bw_window_osd_labels(BWWindow *handle, const BWOverlayImage *images, int32_t count, int32_t width, int32_t height) {
    BWWindowState *s = state(handle);
    return upload_masks(s, &s->label_masks, &s->label_arguments, &s->label_count, 256, 8*1024*1024, images, count, width, height);
}
int32_t bw_window_osd_text(BWWindow *handle, const BWOverlayImage *images, int32_t count, int32_t width, int32_t height) {
    BWWindowState *s = state(handle);
    return upload_masks(s, &s->osd_masks, &s->osd_arguments, &s->osd_count, 256, 8*1024*1024, images, count, width, height);
}
void bw_window_osd_opacity(BWWindow *handle, float opacity) {
    state(handle)->osd_opacity = isfinite(opacity) ? fmaxf(0, fminf(1, opacity)) : 0;
}
void bw_window_osd_text_opacity(BWWindow *handle, float opacity) {
    state(handle)->osd_text_opacity = isfinite(opacity) ? fmaxf(0, fminf(1, opacity)) : 0;
}
int32_t bw_window_osd_shapes(BWWindow *handle, const BWOsdPrimitive *items, int32_t count, int32_t notice) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (count < 0 || count > 128 || (count && !items)) return fail(@"Invalid OSD primitives");
        for (int i = 0; i < count; ++i) {
            const video_Main_OsdParameters *p = &items[i].p;
            if (!isfinite(p->x) || !isfinite(p->y) || !isfinite(p->width) || !isfinite(p->height) ||
                !isfinite(p->canvas_width) || !isfinite(p->canvas_height) || !isfinite(p->radius) ||
                p->width <= 0 || p->height <= 0 || p->canvas_width <= 0 || p->canvas_height <= 0 ||
                p->canvas_width > 16384 || p->canvas_height > 16384 || p->kind > 4)
                return fail(@"Invalid OSD geometry");
        }
        NSMutableData *__strong *target = notice ? &s->notice_shapes : &s->osd_shapes;
        if (!*target) *target = [NSMutableData data];
        (*target).length = count * sizeof *items;
        if (count) memcpy((*target).mutableBytes, items, count * sizeof *items);
        return 0;
    }
}

int32_t bw_window_render_plan(BWWindow *handle, const BWRenderPass *passes, int32_t count,
    const float *weights, int32_t weight_count) {
    if ((count && !passes) || count < 0 || count > 32) return fail(@"Invalid render plan");
    if (weight_count < 0 || weight_count > 16777216 || (weight_count && !weights)) return fail(@"Invalid filter coefficients");
    for (int i = 0; i < count; ++i) {
        if (passes[i].kind < 0 || passes[i].kind > 6 || passes[i].axis < 0 || passes[i].axis > 1 ||
            passes[i].width < 1 || passes[i].height < 1 || passes[i].width > 16384 || passes[i].height > 16384)
            return fail(@"Invalid render pass");
        if (!isfinite(passes[i].antiring) || passes[i].antiring < 0 || passes[i].antiring > 1 || !bw_weights_fit(&passes[i], weight_count))
            return fail(@"Invalid filter rows");
    }
    BWWindowState *s = state(handle);
    id<MTLBuffer> buffer = weight_count ? [s->device newBufferWithBytes:weights length:weight_count * sizeof *weights options:MTLResourceStorageModeShared] : nil;
    if (weight_count && !buffer) return fail(@"Filter coefficient allocation failed");
    s->filter_weights = buffer; s->weight_count = weight_count;
    s->render_plan = [NSMutableData dataWithBytes:passes length:count * sizeof *passes];
    s->render_textures = [NSMutableArray array];
    s->video_dirty = YES;
    return 0;
}
int32_t bw_window_hdr_adaptive(BWWindow *handle, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail(@"Invalid adaptive HDR mode");
    BWWindowState *s = state(handle);
    if (s->hdr_adaptive != (enabled != 0)) {
        s->hdr_adaptive = enabled != 0; reset_hdr(s); s->hdr_dirty = YES; s->video_dirty = YES;
        if (!enabled) { s->histogram = nil; s->hdr_bins = nil; s->hdr_levels = nil; s->hdr_history[0] = s->hdr_history[1] = nil; }
    }
    return 0;
}
int32_t bw_window_tone(BWWindow *handle, const video_Main_ToneParameters *parameters, int32_t peak_source) {
    if (!parameters || !isfinite(parameters->peak) || parameters->peak < 100 || parameters->peak > 10000 ||
        parameters->curve > 3 || parameters->hdr > 1 || parameters->compress > 1 || peak_source < 0 || peak_source > 4) return fail(@"Invalid tone mapping parameters");
    BWWindowState *s = state(handle);
    if (memcmp(&s->tone, parameters, sizeof s->tone)) { s->tone = *parameters; s->video_dirty = YES; }
    s->peak_source = peak_source;
    return 0;
}
int32_t bw_window_deband(BWWindow *handle, int32_t enabled) {
    if (enabled != 0 && enabled != 1) return fail(@"Invalid deband mode");
    BWWindowState *s = state(handle);
    if (s->deband != (enabled != 0)) {
        s->deband = enabled != 0; s->color_dirty = YES; s->video_dirty = YES;
        if (!enabled) for (int i = 0; i < 3; ++i) s->debanded[i] = nil;
    }
    return 0;
}
static NSArray<id<MTLResource>> *resources(BWWindowState *s);
BWRenderStats bw_window_render_stats(BWWindow *handle) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        BWRenderStats result = s->render_stats;
        result.display = [s->feedback snapshot]; result.frame_limit = s->frame_limit;
        [s->drawables copyStats:&result];
        result.hdr = s->tone.hdr; result.source_peak = s->tone.hdr ? s->tone.peak : 0; result.peak_source = s->peak_source;
        if (s->hdr_adaptive && s->tone.hdr && s->hdr_reported_peak > 0) {
            result.source_peak = s->hdr_reported_peak; result.peak_source = 5;
        }
        result.intermediate_bytes = s->compute_input.allocatedSize + s->compute_output.allocatedSize + s->histogram.allocatedSize;
        result.intermediate_bytes += s->lut_table.allocatedSize + s->lut_output.allocatedSize + s->linear.allocatedSize + s->composition.allocatedSize + s->filter_weights.allocatedSize;
        for (int i = 0; i < 3; ++i) result.intermediate_bytes += s->debanded[i].allocatedSize + s->unpacked[i].allocatedSize;
        for (id<MTLTexture> t in s->render_textures) result.intermediate_bytes += t.allocatedSize;
        for (id<MTLTexture> t in s->hook_textures) result.intermediate_bytes += t.allocatedSize;
        for (id<MTLTexture> t in s->hdr_levels) result.intermediate_bytes += t.allocatedSize;
        result.intermediate_bytes += s->hdr_bins.allocatedSize;
        for (int i = 0; i < 2; ++i) result.intermediate_bytes += s->hdr_history[i].allocatedSize;
        NSMutableSet<id<MTLResource>> *live = [NSMutableSet setWithArray:resources(s)];
        for (int i = 0; i < 2; ++i) {
            BWGPUFrame *frame = s->slots[i];
            if (frame->resources) [live addObjectsFromArray:frame->resources];
            [live addObject:frame->trap];
            if (frame->hdr_readback) [live addObject:frame->hdr_readback];
            for (int j = 0; j < BW_MAX_SHADER_HOOKS; ++j) if (frame->hook_traps[j]) [live addObject:frame->hook_traps[j]];
            for (int j = 0; j < 3; ++j) if (frame->planes[j]) [live addObject:frame->planes[j]];
        }
        for (id<MTLResource> r in live) result.resource_bytes += r.allocatedSize;
        return result;
    }
}
static id<MTLTexture> texture(BWWindowState *s, NSUInteger width, NSUInteger height) {
    MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float
        width:width height:height mipmapped:NO];
    d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
    d.storageMode = MTLStorageModePrivate;
    return [s->device newTextureWithDescriptor:d];
}
static id<MTLRenderCommandEncoder> begin(BWWindowState *s, id<MTLCommandBuffer> commands,
    id<MTLTexture> target, id<MTLRenderPipelineState> pipeline, int slot, int kind, int axis) {
    ++s->render_stats.passes;
    MTLRenderPassDescriptor *pass = [MTLRenderPassDescriptor renderPassDescriptor];
    pass.colorAttachments[0].texture = target;
    pass.colorAttachments[0].loadAction = MTLLoadActionClear;
    pass.colorAttachments[0].storeAction = MTLStoreActionStore;
    pass.colorAttachments[0].clearColor = MTLClearColorMake(0, 0, 0, 1);
    if (s->profile_requested) {
        if (s->current->profile_pass_count >= BW_RENDER_PROFILE_SLOTS || slot < 0 || slot >= BW_RENDER_PROFILE_SLOTS) {
            fail(@"Too many profiled passes"); return nil;
        }
        NSUInteger index = s->current->profile_pass_count++;
        s->current->profile_slots[index] = slot;
        s->current->profile_pending[index] = (BWRenderPassStats){.kind = kind, .axis = axis,
            .width = (int32_t)target.width, .height = (int32_t)target.height};
        if (s->current->profile_buffer) {
            MTLRenderPassSampleBufferAttachmentDescriptor *sample = pass.sampleBufferAttachments[0];
            sample.sampleBuffer = s->current->profile_buffer;
            sample.startOfVertexSampleIndex = index * 4;
            sample.endOfVertexSampleIndex = index * 4 + 1;
            sample.startOfFragmentSampleIndex = index * 4 + 2;
            sample.endOfFragmentSampleIndex = index * 4 + 3;
        }
    }
    id<MTLRenderCommandEncoder> encoder = [commands renderCommandEncoderWithDescriptor:pass];
    [encoder setRenderPipelineState:pipeline];
    YugoTrapSlot trap_slot = {s->trap.gpuAddress};
    [encoder setVertexBytes:&trap_slot length:sizeof trap_slot atIndex:YUGO_TRAP_BUFFER];
    [encoder setFragmentBytes:&trap_slot length:sizeof trap_slot atIndex:YUGO_TRAP_BUFFER];
    [encoder useResource:s->trap usage:MTLResourceUsageRead | MTLResourceUsageWrite
                 stages:MTLRenderStageVertex | MTLRenderStageFragment];
    return encoder;
}
static void profile_begin_frame(BWWindowState *s) {
    s->current->profile_pass_count = 0; s->current->hdr_measured = NO;
    for (int i = 0; i < BW_MAX_SHADER_HOOKS; ++i) if (s->current->hook_traps[i]) memset(s->current->hook_traps[i].contents, 0, sizeof(YugoTrapRecord));
    if (s->current->profile_buffer)
        [s->device sampleTimestamps:&s->current->profile_cpu_start gpuTimestamp:&s->current->profile_gpu_start];
}
static void profile_complete(BWWindowState *s, BWGPUFrame *frame) {
    if (!s->profile_requested || !frame->profile_pass_count) return;
    NSData *resolved = nil;
    MTLTimestamp cpu_end = 0, gpu_end = 0;
    if (frame->profile_buffer) {
        [s->device sampleTimestamps:&cpu_end gpuTimestamp:&gpu_end];
        resolved = [frame->profile_buffer resolveCounterRange:NSMakeRange(0, 4 * frame->profile_pass_count)];
    }
    for (NSUInteger i = 0; i < frame->profile_pass_count; ++i) {
        BWRenderPassStats pending = frame->profile_pending[i];
        BWRenderPassStats *result = &s->profile_stats[frame->profile_slots[i]];
        profile_invocation(result, pending.kind, pending.axis, pending.width, pending.height);
        if (resolved.length >= (i + 1) * 4 * sizeof(MTLCounterResultTimestamp)) {
            const MTLCounterResultTimestamp *values = resolved.bytes;
            uint64_t times[4];
            for (int j = 0; j < 4; ++j) times[j] = values[4 * i + j].timestamp;
            profile_accumulate(result, times, frame->profile_cpu_start, frame->profile_gpu_start, cpu_end, gpu_end);
        }
    }
}
static void stage_time(BWStageTiming *stage, double started) {
    double elapsed = CACurrentMediaTime() - started;
    ++stage->samples; stage->seconds += elapsed;
    stage->max_seconds = fmax(stage->max_seconds, elapsed);
}
static NSArray<id<MTLResource>> *resources(BWWindowState *s) {
    NSMutableArray<id<MTLResource>> *items = [NSMutableArray array];
    #define KEEP(r) do { if ((r) && ![items containsObject:(r)]) [items addObject:(r)]; } while (0)
    KEEP(s->compute_input); KEEP(s->compute_output); KEEP(s->histogram);
    KEEP(s->linear); KEEP(s->composition); KEEP(s->filter_weights);
    KEEP(s->overlay_masks); KEEP(s->osd_masks); KEEP(s->label_masks); KEEP(s->blue_noise);
    for (int i = 0; i < 3; ++i) { KEEP(s->unpacked[i]); KEEP(s->debanded[i]); KEEP(s->planes[i]); }
    for (id<MTLTexture> t in s->render_textures) KEEP(t);
    for (id<MTLTexture> t in s->hook_textures) KEEP(t);
    for (int i = 0; i < BW_MAX_SHADER_HOOKS; ++i) KEEP(s->current->hook_traps[i]);
    KEEP(s->lut_table); KEEP(s->lut_output);
    KEEP(s->trap); KEEP(s->current->hdr_readback);
    for (id<MTLTexture> t in s->hdr_levels) KEEP(t);
    KEEP(s->hdr_bins);
    for (int i = 0; i < 2; ++i) KEEP(s->hdr_history[i]);
    #undef KEEP
    return items;
}
static int32_t check_completion(BWWindowState *s, BWGPUFrame *frame, id<MTLCommandBuffer> commands) {
    if (commands.status == MTLCommandBufferStatusError) return fail(commands.error.localizedDescription);
    profile_complete(s, frame);
    double elapsed = commands.GPUEndTime - commands.GPUStartTime;
    if (commands.GPUStartTime > 0 && isfinite(elapsed) && elapsed >= 0) {
        ++s->render_stats.gpu_samples;
        s->render_stats.gpu_seconds += elapsed;
        s->render_stats.gpu_max_seconds = fmax(s->render_stats.gpu_max_seconds, elapsed);
        double latency = commands.GPUEndTime - frame->submitted;
        if (isfinite(latency) && latency >= 0) {
            ++s->render_stats.completion.samples; s->render_stats.completion.seconds += latency;
            s->render_stats.completion.max_seconds = fmax(s->render_stats.completion.max_seconds, latency);
        }
    }
    YugoTrapRecord record;
    memcpy(&record, frame->trap.contents, sizeof record);
    if (record.state) {
        if (record.site < video_trap_site_count) {
            const YugoTrapSiteInfo *site = &video_trap_sites[record.site];
            snprintf(error_text, sizeof error_text, "Yugo GPU trap: %s:%u: %s", site->file, site->line, site->message);
        } else snprintf(error_text, sizeof error_text, "Yugo GPU trap at unknown site %u", record.site);
        return BW_FAILED;
    }
    for (NSUInteger i = 0; i < frame->hook_owners.count; ++i) {
        if (!frame->hook_traps[i]) continue;
        memcpy(&record, frame->hook_traps[i].contents, sizeof record);
        if (!record.state) continue;
        BWShaderHook *hook = frame->hook_owners[i];
        NSDictionary *site = record.site < hook.sites.count ? hook.sites[record.site] : nil;
        return fail([NSString stringWithFormat:@"Yugo shader '%@' trapped at %@:%@: %@", hook.name,
            site[@"file"] ?: @"unknown source", site[@"line"] ?: @0, site[@"message"] ?: @"unknown site"]);
    }
    if (frame->hdr_measured && frame->epoch == s->epoch && frame->hdr_generation == s->hdr_generation) {
        float peak; memcpy(&peak, frame->hdr_readback.contents, sizeof peak);
        if (isfinite(peak) && peak >= 1 && peak <= 100) s->hdr_reported_peak = peak * 100;
    }
    return 0;
}
static int32_t complete(BWWindowState *s, id<MTLCommandBuffer> commands) {
    BWGPUFrame *frame = s->current;
    frame->submitted = CACurrentMediaTime();
    frame->epoch = s->epoch;
    frame->resources = resources(s);
    frame->hook_owners = [s->hooks copy];
    [commands commit];
    stage_time(&s->render_stats.submit, frame->submitted);
    if (s->asynchronous) {
        frame->commands = commands;
        ++s->pending;
        s->render_stats.in_flight = s->pending;
        s->render_stats.in_flight_peak = MAX(s->render_stats.in_flight_peak, s->pending);
        return 0;
    }
    double started = CACurrentMediaTime();
    [commands waitUntilCompleted];
    stage_time(&s->render_stats.wait, started);
    int32_t result = check_completion(s, frame, commands);
    ++s->render_stats.completed;
    if (result < 0) ++s->render_stats.failed; else ++s->render_stats.shown;
    frame->resources = nil; frame->drawable = nil; frame->hook_owners = nil;
    return result;
}
int32_t bw_window_frame_limit(BWWindow *handle, int32_t frames) {
    BWWindowState *s = state(handle);
    if (frames < 1 || frames > 2 || s->pending) return fail(@"GPU frame limit requires 1 or 2 and no pending commands");
    s->frame_limit = frames; s->head = 0; return 0;
}
void bw_window_display_feedback(BWWindow *handle, int32_t enabled) { [state(handle)->feedback enable:enabled != 0]; }
int32_t bw_window_pending(BWWindow *handle) { return (int32_t)state(handle)->pending; }
void bw_window_frame_timing(BWWindow *handle, double pts, int64_t generation, double speed, int32_t paused) {
    state(handle)->frame_timing = (BWPresentation){.pts = pts, .generation = generation, .speed = speed, .paused = paused};
}
void bw_window_invalidate(BWWindow *handle, int32_t clear_video) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        ++s->epoch; s->reserved_drawable = nil;
        [s->feedback invalidate];
        [s->drawables invalidate];
        if (clear_video) {
            reset_hdr(s); s->hdr_dirty = NO; s->hdr_levels = nil; s->hdr_bins = nil;
            s->linear = nil; s->processed = nil; s->render_textures = [NSMutableArray array];
            s->hook_textures = [NSMutableArray array]; s->lut_output = nil; s->source_frame = 0;
            s->source_dirty = s->color_dirty = s->video_dirty = NO;
        }
    }
}
BWPresentation bw_window_complete(BWWindow *handle) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (s->gpu_failed) { snprintf(error_text, sizeof error_text, "%s", s->gpu_error); return (BWPresentation){.kind = BW_PRESENT_FAILED}; }
        if (!s->pending) return (BWPresentation){0};
        BWGPUFrame *frame = s->slots[s->head];
        id<MTLCommandBuffer> commands = frame->commands;
        if (commands.status != MTLCommandBufferStatusCompleted && commands.status != MTLCommandBufferStatusError)
            return (BWPresentation){0};
        BWPresentation result = frame->result;
        if (check_completion(s, frame, commands) < 0) {
            s->gpu_failed = YES; snprintf(s->gpu_error, sizeof s->gpu_error, "%s", error_text);
            ++s->render_stats.failed; result.kind = BW_PRESENT_FAILED;
        } else {
            CGSize size = [s->window.contentView convertSizeToBacking:s->window.contentView.bounds.size];
            BOOL valid = frame->epoch == s->epoch && !s->closed &&
                (s->offscreen || (s->window.visible && !s->window.miniaturized &&
                frame->drawable.texture.width == (NSUInteger)size.width && frame->drawable.texture.height == (NSUInteger)size.height));
            if (valid) {
                // Already complete: never wait here. Deferring presentation lets
                // seeks/resizes discard old work before it reaches the display.
                if (frame->drawable) {
                    BWDisplayFeedback *feedback = s->feedback;
                    uint64_t ticket = [feedback reserve];
                    if (ticket) {
                        double requested = CACurrentMediaTime(), gpu_end = commands.GPUEndTime;
                        BWPresentation tag = frame->result;
                        [frame->drawable addPresentedHandler:^(id<MTLDrawable> shown) {
                            [feedback record:shown.presentedTime requested:requested gpuEnd:gpu_end tag:tag epoch:ticket];
                        }];
                    }
                    [frame->drawable present];
                }
                result.displayed = 1; ++s->render_stats.shown;
            } else ++s->render_stats.stale;
        }
        // Yugo system.Clock.monotonic and audio snapshots use CLOCK_MONOTONIC.
        // Core Animation/Metal timestamps use uptime, with a different sleep
        // history. Keep GPU durations in that domain, but never mix its absolute
        // timestamp with the player's audio clock.
        struct timespec observed;
        clock_gettime(CLOCK_MONOTONIC, &observed);
        result.time = observed.tv_sec + observed.tv_nsec / 1e9;
        frame->commands = nil; frame->drawable = nil; frame->resources = nil; frame->hook_owners = nil;
        --s->pending; s->head = (s->head + 1) % s->frame_limit;
        s->render_stats.in_flight = s->pending; ++s->render_stats.completed;
        return result;
    }
}
static int32_t select_slot(BWWindowState *s) {
    if (s->gpu_failed) { snprintf(error_text, sizeof error_text, "%s", s->gpu_error); return BW_FAILED; }
    if (s->pending >= s->frame_limit) { ++s->render_stats.gpu_busy; return 1; }
    s->current = s->slots[(s->head + s->pending) % s->frame_limit];
    s->trap = s->current->trap;
    return 0;
}

static YugoView words(YugoView bytes) { return (YugoView){bytes.address, bytes.count / 2}; }
static int32_t encode_source(BWWindowState *s, id<MTLCommandBuffer> commands) {
    if (!s->linear) return 0;
    // Source hooks and HDR analysis must see unmodified linear light.
    const BWRenderPass *first = s->render_plan.bytes;
    BOOL inverse = s->render_plan.length && first->kind == 4 && first->axis == 0 &&
        first->width == (int)s->linear.width && first->height == (int)s->linear.height &&
        !s->hooks.count && !s->hdr_adaptive;
    if (inverse != s->inverse_sigmoid) {
        s->inverse_sigmoid = inverse;
        s->color_dirty = s->video_dirty = YES;
        s->render_textures = [NSMutableArray array];
    }
    if (!s->color_dirty) return 0;
    BOOL cubic = s->quality.cubic && (s->source.p.subsample_x > 1 || s->source.p.subsample_y > 1);
    enum { ChromaCubic = 1, ChromaSampleR32F = 2 };
    BOOL sampled = s->device.supports32BitFloatFiltering;
    uint32_t chroma = (cubic ? ChromaCubic : 0) | (sampled ? ChromaSampleR32F : 0);
    if (s->source_dirty && !s->deband) s->unpacked[0] = nil;
    for (int i = s->deband ? 0 : 1; i < 3; ++i) {
        if (!s->source_dirty && s->unpacked[i]) continue;
        NSUInteger w = i ? s->source.p.chroma_width : s->source.p.width;
        NSUInteger h = i ? s->source.p.chroma_height : s->source.p.height;
        if (!s->unpacked[i] || s->unpacked[i].width != w || s->unpacked[i].height != h) {
            MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatR32Float width:w height:h mipmapped:NO];
            d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead; d.storageMode = MTLStorageModePrivate;
            s->unpacked[i] = [s->device newTextureWithDescriptor:d];
            if (!s->unpacked[i]) return fail(@"Source plane allocation failed");
        }
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->unpacked[i], s->pairs && i ? s->pair_pipeline : s->plane_pipeline, 38 + i, BW_PASS_UNPACK_Y + i, 0);
        if (!encoder) return fail(@"Could not encode source unpacking");
        YugoView plane = i == 0 ? s->source.y : i == 1 ? s->source.cb : s->source.cr;
        video_Main_video_plane_arguments args = {.plane = plane, .words = words(plane), .p = s->source.p, .width = (uint32_t)w};
        video_Main_video_pair_plane_arguments pair = {.pairs = plane, .words = args.words, .p = args.p, .width = args.width, .channel = i == 2};
        if (s->pairs && i) [encoder setFragmentBytes:&pair length:sizeof pair atIndex:YUGO_ARGUMENTS_BUFFER];
        else [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:s->planes[i] usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes;
    }
    s->source_dirty = NO;
    // Only chroma is sampled multiple times by color conversion. Luma can
    // be filtered in the color pass without a full-resolution scratch texture.
    video_Main_DebandParameters deband = {.width=s->source.p.width, .height=s->source.p.height,
        .seed=1, .radius=s->quality.radius, .strength=s->quality.strength, .grain=s->quality.grain};
    if (s->deband) for (int i = 1; i < 3; ++i) {
        NSUInteger w = s->source.p.chroma_width, h = s->source.p.chroma_height;
        if (!s->debanded[i] || s->debanded[i].width != w || s->debanded[i].height != h) {
            MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatR32Float width:w height:h mipmapped:NO];
            d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead; d.storageMode = MTLStorageModePrivate;
            s->debanded[i] = [s->device newTextureWithDescriptor:d];
            if (!s->debanded[i]) return fail(@"Deband allocation failed");
        }
        int kind = i == 1 ? BW_PASS_DEBAND_CB : BW_PASS_DEBAND_CR;
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->debanded[i], s->deband_pipeline, i, kind, 0);
        if (!encoder) return fail(@"Could not encode deband pass");
        video_Main_video_deband_plane_arguments args = {.image = {s->unpacked[i].gpuResourceID._impl, (uint32_t)w, (uint32_t)h}, .p = s->source.p,
            .sampled = sampled, .d = deband};
        args.d.width = w; args.d.height = h; args.d.seed = (uint32_t)i + 1;
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:s->unpacked[i] usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes;
    }
    id<MTLRenderPipelineState> color = s->deband ? s->deband_color_pipeline : s->color_pipeline;
    id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->linear, color, s->deband ? 0 : 3,
        s->deband ? BW_PASS_DEBAND_COLOR : BW_PASS_COLOR, 0);
    if (!encoder) return fail(@"Could not encode color conversion");
    YugoTexture views[3];
    for (int i = s->deband ? 0 : 1; i < 3; ++i) {
        id<MTLTexture> plane = s->deband && i != 0 ? s->debanded[i] : s->unpacked[i];
        views[i] = (YugoTexture){plane.gpuResourceID._impl, (uint32_t)plane.width, (uint32_t)plane.height};
        [encoder useResource:plane usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    }
    if (s->deband) {
        video_Main_video_color_debanded_arguments args = {.p = s->source.p, .y=views[0], .cb=views[1], .cr=views[2],
            .d=deband, .chroma=chroma, .inverse=inverse};
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    } else {
        [encoder useResource:s->planes[0] usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        video_Main_video_color_direct_arguments args = {.p = s->source.p, .y=s->source.y, .words=words(s->source.y), .width=(uint32_t)s->source.p.width,
            .cb=views[1], .cr=views[2], .chroma=chroma, .inverse=inverse};
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    }
    [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
    ++s->render_stats.video_passes; s->color_dirty = NO;
    return 0;
}
#include "compute.h"
#include "hdr_renderer.h"

// Textures follow execution order. Trap records and profiler slots keep the
// original CLI index, even if a reload moves a hook into a different stage.
static int32_t encode_hooks(BWWindowState *s, id<MTLCommandBuffer> commands, BWShaderStage stage,
                            id<MTLTexture> __strong *image, NSUInteger *texture_index) {
    id<MTLTexture> input = *image, original = input;
    for (NSUInteger i = 0; s->hooks_enabled && i < s->hooks.count; ++i) {
        BWShaderHook *hook = s->hooks[i];
        if (hook.stage != stage) continue;
        NSUInteger index = (*texture_index)++;
        if (index == s->hook_textures.count) {
            id<MTLTexture> t = texture(s, input.width, input.height);
            if (!t) return fail(@"Shader intermediate allocation failed");
            [s->hook_textures addObject:t];
        } else if (s->hook_textures[index].width != input.width || s->hook_textures[index].height != input.height) {
            id<MTLTexture> t = texture(s, input.width, input.height);
            if (!t) return fail(@"Shader intermediate allocation failed");
            s->hook_textures[index] = t;
        }
        if (!s->current->hook_traps[i]) {
            s->current->hook_traps[i] = [s->device newBufferWithLength:sizeof(YugoTrapRecord) options:MTLResourceStorageModeShared];
            if (!s->current->hook_traps[i]) return fail(@"Shader trap allocation failed");
            memset(s->current->hook_traps[i].contents, 0, sizeof(YugoTrapRecord));
        }
        id<MTLTexture> output = s->hook_textures[index];
        hook_Main_HookParameters params = hook.parameters;
        params.time = (float)fmax(-1e9, fmin(1e9, s->source_pts)); params.frame = s->source_frame;
        if (hook.compute) {
            if (!stage_compute(s, commands, input, nil)) return fail(@"Could not stage compute hook");
            NSUInteger pixels = input.width * input.height;
            BWComputeArguments args = {{s->compute_input.gpuAddress, pixels}, {s->compute_output.gpuAddress, pixels}, params};
            if (!run_compute(s, commands, hook.compute, input, s->compute_output, s->current->hook_traps[i],
                             &args, sizeof args)) return fail(@"Could not dispatch compute hook");
            id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
            if (!copy) return fail(@"Could not copy compute hook result");
            [copy copyFromBuffer:s->compute_output sourceOffset:0 sourceBytesPerRow:input.width*8 sourceBytesPerImage:pixels*8
                sourceSize:MTLSizeMake(input.width,input.height,1) toTexture:output destinationSlice:0 destinationLevel:0
                destinationOrigin:MTLOriginMake(0,0,0)];
            [copy endEncoding];
            input = output;
            continue;
        }
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, output, hook.pipeline, 41 + (int)i, BW_PASS_HOOK, (int)i);
        if (!encoder) return fail(@"Could not encode shader hook");
        YugoTrapSlot slot = {s->current->hook_traps[i].gpuAddress};
        [encoder setVertexBytes:&slot length:sizeof slot atIndex:YUGO_TRAP_BUFFER];
        [encoder setFragmentBytes:&slot length:sizeof slot atIndex:YUGO_TRAP_BUFFER];
        [encoder useResource:s->current->hook_traps[i] usage:MTLResourceUsageRead | MTLResourceUsageWrite stages:MTLRenderStageVertex | MTLRenderStageFragment];
        YugoTexture view = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height};
        if (hook.aux != BWNoAux) {
            id<MTLTexture> aux = hook.aux == BWSourceAux ? s->linear : original;
            BWAuxArguments args = {view, {aux.gpuResourceID._impl, (uint32_t)aux.width, (uint32_t)aux.height}, params};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
            [encoder useResource:aux usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        } else {
            hook_Main_hook_fragment_arguments args = {.image = view, .p = params};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        }
        [encoder useResource:input usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes; input = output;
    }
    *image = input;
    return 0;
}

static int32_t encode_video(BWWindowState *s, id<MTLCommandBuffer> commands) {
    if (!s->linear || !s->video_dirty) return 0;
    if (!s->render_plan) return fail(@"Missing Yugo render plan");
    const BWRenderPass *passes = s->render_plan.bytes;
    NSUInteger count = s->render_plan.length / sizeof *passes;
    id<MTLTexture> input = s->linear;
    NSUInteger hook_index = 0;
    if (encode_hooks(s, commands, BWPreScale, &input, &hook_index) < 0) return BW_FAILED;
    BOOL post_scale = NO;
    NSUInteger target = 0;
    for (NSUInteger i = s->inverse_sigmoid ? 1 : 0; i < count; ++i) {
        BWRenderPass p = passes[i];
        uint32_t sigmoid = 0;
        if ((p.kind == 0 || p.kind == 1 || p.kind == 3 || p.kind == 5 || p.kind == 6) && i + 1 < count) {
            BWRenderPass next = passes[i + 1];
            if (next.kind == 4 && next.width == p.width && next.height == p.height)
                sigmoid = 1 + next.axis;
        }
        if (p.kind == 5 && (p.width != 2 * (int)input.width || p.height != 2 * (int)input.height))
            return fail(@"EWA 2x pass does not match input dimensions");
        if (p.kind == 6) {
            int source = (int)(p.axis ? input.height : input.width);
            int dest = p.axis ? p.height : p.width;
            if ((dest != 2 * source && source != 2 * dest) ||
                (p.axis ? p.width != (int)input.width : p.height != (int)input.height))
                return fail(@"Lanczos3 2x pass does not match input dimensions");
        }
        if (p.kind == 2 && !post_scale) {
            if (encode_hooks(s, commands, BWPostScale, &input, &hook_index) < 0) return BW_FAILED;
            post_scale = YES;
        }
        if (target == s->render_textures.count) {
            id<MTLTexture> t = texture(s, p.width, p.height);
            if (!t) return fail(@"Render intermediate allocation failed");
            [s->render_textures addObject:t];
        }
        id<MTLTexture> output = s->render_textures[target++];
        BOOL adaptive = s->hdr_adaptive && s->tone.hdr && s->hdr_history_valid;
        id<MTLRenderPipelineState> pipelines[] = {s->scale_pipeline, s->filter_pipeline,
            adaptive ? s->adaptive_tone_pipeline : s->tone_pipeline, s->ewa_pipeline, s->sigmoid_pipeline, s->ewa2_pipeline,
            s->filter2_pipeline};
        const int stages[] = {BW_PASS_BILINEAR, BW_PASS_FILTER, BW_PASS_TONE, BW_PASS_EWA, BW_PASS_SIGMOID, BW_PASS_EWA, BW_PASS_FILTER};
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, output, pipelines[p.kind],
            4 + (int)i, stages[p.kind], p.axis);
        if (!encoder) return fail(@"Could not encode video filter");
        if (p.kind == 4) {
            video_Main_video_sigmoid_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height}, .forward = p.axis};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else if (p.kind == 5) {
            video_Main_video_ewa2_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
                .antiring = p.antiring, .sigmoid = sigmoid};
            memcpy(&args.taps, s->filter_weights.contents, sizeof args.taps);
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else if (p.kind == 3) {
            video_Main_video_ewa_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
                .antiring = p.antiring, .sigmoid = sigmoid};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else if (p.kind == 2 && adaptive) {
            id<MTLTexture> history = s->hdr_history[s->hdr_index];
            video_Main_video_tone_adaptive_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
                .history = {history.gpuResourceID._impl, 1, 1}, .p = s->tone};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
            [encoder useResource:history usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        } else if (p.kind == 2) {
            video_Main_video_tone_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height}, .p = s->tone};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else if (p.kind == 6) {
            video_Main_video_filter2_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
                .p = {.axis = p.axis, .size = (uint32_t)(p.axis ? input.height : input.width), .output_size = p.axis ? p.height : p.width,
                    .antiring = p.antiring, .sigmoid = sigmoid}};
            memcpy(&args.weights, (const float *)s->filter_weights.contents + p.row_offset, sizeof args.weights);
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else if (p.kind == 1) {
            video_Main_video_filter_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
                .table = {s->filter_weights.gpuAddress, s->weight_count / 4},
                .p = {.axis = p.axis, .size = (uint32_t)(p.axis ? input.height : input.width), .output_size = p.axis ? p.height : p.width,
                    .row = p.row_offset / 4, .taps = p.taps, .antiring = p.antiring, .sigmoid = sigmoid}};
            [encoder useResource:s->filter_weights usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        } else {
            video_Main_video_scale_arguments args = {
                .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height}, .sigmoid = sigmoid};
            [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        }
        [encoder useResource:input usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
        [encoder endEncoding];
        ++s->render_stats.video_passes;
        input = output;
        if (sigmoid) ++i;
    }
    if (!post_scale && encode_hooks(s, commands, BWPostScale, &input, &hook_index) < 0) return BW_FAILED;
    if (encode_hooks(s, commands, BWDisplay, &input, &hook_index) < 0) return BW_FAILED;
    if (lut_active(s)) {
        if (s->lut_output.width != input.width || s->lut_output.height != input.height) {
            s->lut_output = texture(s, input.width, input.height);
            if (!s->lut_output) return fail(@"LUT intermediate allocation failed");
        }
        id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->lut_output, s->lut_pipeline, 57, BW_PASS_LUT, 0);
        if (!encoder) return fail(@"Could not encode LUT grading");
        video_Main_video_lut_arguments args = {
            .image = {input.gpuResourceID._impl, (uint32_t)input.width, (uint32_t)input.height},
            .table = {s->lut_table.gpuResourceID._impl, (uint32_t)s->lut_table.width, (uint32_t)s->lut_table.height}, .p = s->lut_parameters};
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:input usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder useResource:s->lut_table usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4]; [encoder endEncoding];
        ++s->render_stats.video_passes;
    }
    s->processed = lut_active(s) ? s->lut_output : input;
    s->video_dirty = NO;
    return 0;
}

static int32_t acquire_surface(BWWindowState *s, id<CAMetalDrawable> *drawable, CGSize *output_size) {
    CGSize size = s->offscreen ? CGSizeMake(s->offscreen.width, s->offscreen.height) :
        [s->window.contentView convertSizeToBacking:s->window.contentView.bounds.size];
    *output_size = size; *drawable = nil;
    if (size.width > 16384 || size.height > 16384) return fail(@"Drawable too large");
    if (s->offscreen) return 0;
    if (s->closed || !s->window.visible || s->window.miniaturized || size.width < 1 || size.height < 1) {
        [s->drawables invalidate]; ++s->render_stats.surface_skips; return 1;
    }
    if (s->layer.contentsScale != s->window.backingScaleFactor || !CGSizeEqualToSize(s->layer.drawableSize, size)) {
        [s->drawables invalidate];
        s->layer.contentsScale = s->window.backingScaleFactor; s->layer.drawableSize = size;
    }
    // A resized layer can finish an old request. Recheck the actual texture too.
    *drawable = [s->drawables take:size];
    if (!*drawable) { [s->drawables request:s->layer]; return 1; }
    return 0;
}
int32_t bw_window_ready(BWWindow *handle) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        int32_t slot = select_slot(s);
        if (slot != 0) return slot;
        if (s->reserved_drawable) return 0;
        id<CAMetalDrawable> drawable = nil; CGSize size;
        int32_t result = acquire_surface(s, &drawable, &size);
        if (result == 0) { s->reserved_drawable = drawable; s->reserved_size = size; }
        return result;
    }
}
static int32_t prepare_surface(BWWindowState *s, id<CAMetalDrawable> *drawable, CGSize *size) {
    int32_t slot = select_slot(s);
    if (slot != 0) return slot;
    if (s->reserved_drawable) {
        *drawable = s->reserved_drawable; *size = s->reserved_size;
        s->reserved_drawable = nil; return 0;
    }
    return acquire_surface(s, drawable, size);
}
static void draw_osd_shapes(BWWindowState *s, id<MTLRenderCommandEncoder> encoder,
                            NSData *geometry, float opacity) {
    if (opacity <= 0 || !geometry.length) return;
    [encoder setRenderPipelineState:s->osd_pipeline];
    const BWOsdPrimitive *shapes = geometry.bytes;
    for (NSUInteger i = 0; i < geometry.length / sizeof *shapes; ++i) {
        video_Main_osd_corner_arguments vertex = {shapes[i].p};
        video_Main_osd_color_arguments fragment = {shapes[i].p, opacity};
        [encoder setVertexBytes:&vertex length:sizeof vertex atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder setFragmentBytes:&fragment length:sizeof fragment atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
    }
}
static void draw_osd_text(BWWindowState *s, id<MTLRenderCommandEncoder> encoder, id<MTLBuffer> masks,
                          NSData *arguments, NSUInteger count, float opacity) {
    if (opacity <= 0 || !count) return;
    [encoder setRenderPipelineState:s->osd_text_pipeline];
    [encoder useResource:masks usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    const video_Main_subtitle_color_arguments *items = arguments.bytes;
    for (NSUInteger i = 0; i < count; ++i) {
        video_Main_subtitle_corner_arguments vertex = {items[i].p};
        video_Main_osd_text_color_arguments fragment = {.mask = items[i].mask, .p = items[i].p, .opacity = opacity};
        [encoder setVertexBytes:&vertex length:sizeof vertex atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder setFragmentBytes:&fragment length:sizeof fragment atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
    }
}
static int32_t encode_composition(BWWindowState *s, id<MTLCommandBuffer> commands,
                                  CGSize size, double width, double height) {
    if (!s->composition || s->composition.width != (NSUInteger)size.width ||
        s->composition.height != (NSUInteger)size.height) {
        MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float
            width:(NSUInteger)size.width height:(NSUInteger)size.height mipmapped:NO];
        d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
        d.storageMode = MTLStorageModePrivate;
        s->composition = [s->device newTextureWithDescriptor:d];
        if (!s->composition) return fail(@"Composition texture allocation failed");
    }
    id<MTLRenderCommandEncoder> encoder = begin(s, commands, s->composition, s->copy_pipeline, 36, BW_PASS_COMPOSITION, 0);
    if (!encoder) return fail(@"Could not encode video composition");
    if (s->linear) {
        MTLViewport video_viewport = {floor((size.width-width)/2), floor((size.height-height)/2), width, height, 0, 1};
        [encoder setViewport:video_viewport];
        id<MTLTexture> processed = s->processed;
        video_Main_video_copy_arguments args = {{processed.gpuResourceID._impl, (uint32_t)processed.width, (uint32_t)processed.height}};
        [encoder setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [encoder useResource:processed usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
        [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
        if (s->overlay_count) {
            [encoder setRenderPipelineState:s->subtitle_pipeline];
            [encoder useResource:s->overlay_masks usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
            const video_Main_subtitle_color_arguments *items = s->overlay_arguments.bytes;
            for (NSUInteger i = 0; i < s->overlay_count; ++i) {
                video_Main_subtitle_corner_arguments vertex = {items[i].p};
                [encoder setVertexBytes:&vertex length:sizeof vertex atIndex:YUGO_ARGUMENTS_BUFFER];
                [encoder setFragmentBytes:&items[i] length:sizeof items[i] atIndex:YUGO_ARGUMENTS_BUFFER];
                [encoder drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
            }
        }
    }
    [encoder setViewport:(MTLViewport){0, 0, size.width, size.height, 0, 1}];
    draw_osd_shapes(s, encoder, s->osd_shapes, s->osd_opacity);
    draw_osd_text(s, encoder, s->label_masks, s->label_arguments, s->label_count, s->osd_opacity);
    draw_osd_shapes(s, encoder, s->notice_shapes, s->osd_text_opacity);
    draw_osd_text(s, encoder, s->osd_masks, s->osd_arguments, s->osd_count, s->osd_text_opacity);
    [encoder endEncoding];
    return 0;
}
static int32_t encode_display(BWWindowState *s, id<MTLCommandBuffer> commands, id<CAMetalDrawable> drawable, CGSize size) {
    double encode_start = CACurrentMediaTime();
    BWExtent extent = bw_window_extent((BWWindow *)(__bridge void *)s, s->aspect);
    double width = extent.width, height = extent.height;
    if (size.width > 16384 || size.height > 16384) return fail(@"Drawable too large");
    if (s->linear && (width < 1 || height < 1)) return NO;
    if (encode_source(s, commands) < 0) return BW_FAILED;
    if (encode_hdr(s, commands) < 0) return BW_FAILED;
    if (encode_video(s, commands) < 0) return BW_FAILED;
    id<MTLTexture> image = s->processed;
    BOOL full = image && width == size.width && height == size.height &&
        image.width == (NSUInteger)size.width && image.height == (NSUInteger)size.height;
    BOOL osd = (s->osd_opacity > 0 && (s->osd_shapes.length || s->label_count)) ||
        (s->osd_text_opacity > 0 && (s->notice_shapes.length || s->osd_count));
    if (!full || osd || s->overlay_count) {
        if (encode_composition(s, commands, size, width, height) < 0) return BW_FAILED;
        image = s->composition;
    } else {
        s->composition = nil;
    }
    id<MTLRenderCommandEncoder> output = begin(s, commands, s->offscreen ?: drawable.texture,
        s->quality.output ? s->float_pipeline : s->dither == 2 ? s->blue_pipeline : s->output_pipeline,
        37, s->quality.output ? BW_PASS_OUTPUT_FLOAT : s->dither == 2 ? BW_PASS_OUTPUT_BLUE : s->dither == 1 ? BW_PASS_OUTPUT_ORDERED : BW_PASS_OUTPUT_NONE, 0);
    if (!output) return fail(@"Could not encode output quantization");
    MTLViewport viewport = {0, 0, size.width, size.height, 0, 1};
    [output setViewport:viewport];
    if (s->quality.output) {
        video_Main_video_output_float_arguments args = {
            .image = {image.gpuResourceID._impl, (uint32_t)image.width, (uint32_t)image.height},
            .edr = s->quality.output == 2};
        [output setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    } else if (s->dither == 2) {
        video_Main_video_output_blue_arguments args = {
            .image = {image.gpuResourceID._impl, (uint32_t)image.width, (uint32_t)image.height},
            .ranks = {s->blue_noise.gpuAddress, 4096}};
        [output setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
        [output useResource:s->blue_noise usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    } else {
        video_Main_video_output_arguments args = {
            .image = {image.gpuResourceID._impl, (uint32_t)image.width, (uint32_t)image.height},
            .ordered = s->dither == 1 ? 1 : 0};
        [output setFragmentBytes:&args length:sizeof args atIndex:YUGO_ARGUMENTS_BUFFER];
    }
    [output useResource:image usage:MTLResourceUsageRead stages:MTLRenderStageFragment];
    [output drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
    [output endEncoding];

    stage_time(&s->render_stats.encode, encode_start);
    return YES;
}
int32_t bw_window_takes_surfaces(BWWindow *window) { (void)window; return 1; }

static int32_t copy_surface(BWWindowState *s, id<MTLCommandBuffer> commands, const BWVideoFrame *frame) {
    CVPixelBufferRef image = frame->surface; const video_Main_ColorParameters *p = &frame->color;
    if (!s->surfaces && CVMetalTextureCacheCreate(NULL, NULL, s->device, NULL, &s->surfaces) != kCVReturnSuccess)
        return fail(@"Could not share pictures with the video hardware");
    if (CVPixelBufferGetPlaneCount(image) != 2 || frame->left < 0 || frame->top < 0 || frame->left % 2 || frame->top % 2)
        return fail(@"Unknown layout of a decoded picture");
    NSMutableArray *keep = [NSMutableArray arrayWithObject:(__bridge id)image];
    id<MTLBlitCommandEncoder> copy = [commands blitCommandEncoder];
    if (!copy) return fail(@"Could not encode the copy of a decoded picture");
    const char *problem = NULL;
    for (int i = 0; i < 2 && !problem; ++i) {
        size_t w = i ? p->chroma_width : p->width, h = i ? p->chroma_height : p->height;
        size_t x = i ? frame->left / 2 : frame->left, y = i ? frame->top / 2 : frame->top;
        size_t across = CVPixelBufferGetWidthOfPlane(image, i), down = CVPixelBufferGetHeightOfPlane(image, i);
        if (x + w > across || y + h > down) { problem = "Decoded picture is too small"; break; }
        MTLPixelFormat format = p->sample_bytes == 1 ? (i ? MTLPixelFormatRG8Unorm : MTLPixelFormatR8Unorm) : (i ? MTLPixelFormatRG16Unorm : MTLPixelFormatR16Unorm);
        CVMetalTextureRef shared = NULL;
        if (CVMetalTextureCacheCreateTextureFromImage(NULL, s->surfaces, image, NULL, format, across, down, i, &shared) != kCVReturnSuccess || !shared) {
            problem = "Could not read a decoded picture"; break;
        }
        id<MTLTexture> texture = CVMetalTextureGetTexture(shared);
        [keep addObject:(__bridge_transfer id)shared];
        NSUInteger row = w * p->sample_bytes * (i ? 2 : 1);
        [copy copyFromTexture:texture sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(x, y, 0) sourceSize:MTLSizeMake(w, h, 1)
            toBuffer:s->planes[i] destinationOffset:0 destinationBytesPerRow:row destinationBytesPerImage:row * h];
    }
    [copy endEncoding];
    if (problem) return fail(@(problem));
    // The hardware must not draw over the picture before the copy is made.
    [commands addCompletedHandler:^(id<MTLCommandBuffer> done) { (void)done; [keep removeAllObjects]; }];
    return 0;
}
int32_t bw_window_present(BWWindow *handle, const BWVideoFrame *frame) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        const video_Main_ColorParameters *p = &frame->color;
        if (p->width < 1 || p->height < 1 || p->width > 16384 || p->height > 16384 ||
            p->chroma_width < 1 || p->chroma_width > p->width || p->chroma_height < 1 ||
            p->chroma_height > p->height || (p->sample_bytes != 1 && p->sample_bytes != 2) || !isfinite(frame->display_aspect) || frame->display_aspect <= 0)
            return fail(@"Invalid frame dimensions");
        id<CAMetalDrawable> drawable = nil; CGSize size;
        int32_t surface = prepare_surface(s, &drawable, &size);
        if (surface != 0) return surface;
        double upload_start = CACurrentMediaTime();
        video_Main_video_color_arguments args = {0};
        args.p = *p;
        YugoView *views[] = {&args.y, &args.cb, &args.cr};
        for (int i = 0; i < 3; ++i) {
            size_t bytes = bw_video_plane_size(frame, i);
            if (!bytes) return fail(@"Invalid video plane dimensions");
            if (frame->surface) {
                if (i) bytes *= 2;
                s->planes[i] = i == 2 ? s->planes[1] : s->current->planes[i];
                if (!s->planes[i] || s->planes[i].length != bytes || s->planes[i].storageMode != MTLStorageModePrivate)
                    s->planes[i] = [s->device newBufferWithLength:bytes options:MTLResourceStorageModePrivate];
                if (!s->planes[i]) return fail(@"Video memory allocation failed");
                s->current->planes[i] = s->planes[i];
                *views[i] = (YugoView){s->planes[i].gpuAddress, (int64_t)bytes};
                continue;
            }
            // A paused redraw can still be reading the previous upload from
            // this slot. Keep that buffer alive and stage into a fresh one.
            s->planes[i] = s->current->planes[i];
            if (!s->planes[i] || s->planes[i].length != bytes || s->planes[i].storageMode != MTLStorageModeShared ||
                (s->pending && [s->slots[s->head]->resources containsObject:s->planes[i]]))
                s->planes[i] = [s->device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
            if (!s->planes[i]) return fail(@"Video staging allocation failed");
            if (bw_video_copy_plane(s->planes[i].contents, s->planes[i].length, frame, i) < 0)
                return fail(@"Invalid frame plane or stride");
            s->current->planes[i] = s->planes[i];
            *views[i] = (YugoView){s->planes[i].gpuAddress, (int64_t)bytes};
        }
        double upload_time = CACurrentMediaTime() - upload_start;
        s->render_stats.upload_seconds += upload_time;
        s->render_stats.upload_max_seconds = fmax(s->render_stats.upload_max_seconds, upload_time);
        ++s->render_stats.upload_samples;
        if (!s->linear || s->linear.width != (NSUInteger)p->width || s->linear.height != (NSUInteger)p->height) {
            reset_hdr(s); s->hdr_levels = nil; s->hdr_bins = nil;
            MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float
                width:p->width height:p->height mipmapped:NO];
            d.usage = MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead;
            d.storageMode = MTLStorageModePrivate;
            s->linear = [s->device newTextureWithDescriptor:d];
            if (!s->linear) return fail(@"Linear video texture allocation failed");
        }
        s->aspect = frame->display_aspect;
        s->video_dirty = YES;
        if (s->source.p.transfer != args.p.transfer) reset_hdr(s);
        s->hdr_dirty = YES;
        s->source_dirty = YES; s->color_dirty = YES; s->source = args; s->pairs = frame->surface != NULL;
        s->source_pts = s->frame_timing.pts; ++s->source_frame;
        memset(s->trap.contents, 0, sizeof(YugoTrapRecord));
        id<MTLCommandBuffer> commands = [s->queue commandBuffer];
        if (!commands) return fail(@"Could not create Metal command buffer");
        if (frame->surface && copy_surface(s, commands, frame) < 0) return BW_FAILED;
        profile_begin_frame(s);
        int32_t encoded = encode_display(s, commands, drawable, size);
        if (encoded <= 0) return encoded < 0 ? BW_FAILED : 1;
        s->current->drawable = drawable;
        s->current->result = s->frame_timing;
        s->current->result.kind = BW_PRESENT_VIDEO;
        int32_t result = complete(s, commands);
        if (result == 0 && !s->offscreen) [s->drawables request:s->layer];
        return result;
    }
}
int32_t bw_window_redraw(BWWindow *handle) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        id<CAMetalDrawable> drawable = nil; CGSize size;
        int32_t surface = prepare_surface(s, &drawable, &size);
        if (surface != 0) return surface;
        memset(s->trap.contents, 0, sizeof(YugoTrapRecord));
        id<MTLCommandBuffer> commands = [s->queue commandBuffer];
        if (!commands) return fail(@"Could not create Metal command buffer");
        profile_begin_frame(s);
        int32_t encoded = encode_display(s, commands, drawable, size);
        if (encoded <= 0) return encoded < 0 ? BW_FAILED : 1;
        s->current->drawable = drawable;
        s->current->result = (BWPresentation){.kind = BW_PRESENT_REDRAW};
        int32_t result = complete(s, commands);
        if (result == 0 && !s->offscreen) [s->drawables request:s->layer];
        return result;
    }
}

int32_t bw_window_capture(BWWindow *handle, int32_t width, int32_t height) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (!width) {
            if (s->capturing) s->offscreen = s->usual_target;
            s->capturing = NO; s->usual_target = nil;
            return 0;
        }
        if (s->capturing || !s->linear || width < 1 || height < 1 || width > 16384 || height > 16384)
            return fail(@"Nothing to capture");
        MTLTextureDescriptor *d = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatBGRA8Unorm
            width:(NSUInteger)width height:(NSUInteger)height mipmapped:NO];
        d.usage = MTLTextureUsageRenderTarget;
        d.storageMode = MTLStorageModePrivate;
        id<MTLTexture> target = [s->device newTextureWithDescriptor:d];
        if (!target) return fail(@"Capture target allocation failed");
        s->usual_target = s->offscreen; s->offscreen = target; s->capturing = YES;
        return 0;
    }
}
static BOOL write_picture(NSData *pixels, size_t width, size_t height, size_t stride, NSURL *folder, NSString *name) {
    CGColorSpaceRef color = CGColorSpaceCreateWithName(kCGColorSpaceSRGB);
    CGDataProviderRef provider = CGDataProviderCreateWithCFData((__bridge CFDataRef)pixels);
    CGImageRef image = CGImageCreate(width, height, 8, 32, stride, color,
        (CGBitmapInfo)kCGImageAlphaNoneSkipFirst | kCGBitmapByteOrder32Little, provider, NULL, false, kCGRenderingIntentDefault);
    CGDataProviderRelease(provider); CGColorSpaceRelease(color);
    if (!image) return NO;
    NSData *png = [[[NSBitmapImageRep alloc] initWithCGImage:image] representationUsingType:NSBitmapImageFileTypePNG properties:@{}];
    CGImageRelease(image);
    if (!png || ![NSFileManager.defaultManager createDirectoryAtURL:folder withIntermediateDirectories:YES attributes:nil error:NULL]) return NO;
    for (int i = 1; i < 10000; ++i) {
        NSString *file = i == 1 ? [name stringByAppendingString:@".png"] : [NSString stringWithFormat:@"%@ %d.png", name, i];
        NSError *error = nil;
        if ([png writeToURL:[folder URLByAppendingPathComponent:file] options:NSDataWritingWithoutOverwriting error:&error]) return YES;
        if (error.code != NSFileWriteFileExistsError) return NO;
    }
    return NO;
}
int32_t bw_window_capture_save(BWWindow *handle, const char *folder, const char *name) {
    @autoreleasepool {
        BWWindowState *s = state(handle);
        if (!s->capturing) return fail(@"No capture was started");
        size_t width = s->offscreen.width, height = s->offscreen.height, stride = (width * 4 + 255) & ~(size_t)255;
        BWGPUFrame *slot = [BWGPUFrame new], *usual = s->current;
        slot->trap = [s->device newBufferWithLength:sizeof(YugoTrapRecord) options:MTLResourceStorageModeShared];
        id<MTLBuffer> pixels = [s->device newBufferWithLength:stride * height options:MTLResourceStorageModeShared];
        id<MTLCommandBuffer> commands = [s->queue commandBuffer];
        if (!slot->trap || !pixels || !commands) return fail(@"Capture allocation failed");
        float controls = s->osd_opacity, notice = s->osd_text_opacity;
        BOOL asynchronous = s->asynchronous, profile = s->profile_requested;
        int32_t output = s->quality.output;
        s->current = slot; s->trap = slot->trap; s->osd_opacity = s->osd_text_opacity = 0;
        s->asynchronous = s->profile_requested = NO;
        s->quality.output = 0;
        int32_t result = encode_display(s, commands, nil, CGSizeMake(width, height)) > 0 ? 0 : BW_FAILED;
        if (result == 0) {
            id<MTLBlitCommandEncoder> blit = [commands blitCommandEncoder];
            [blit copyFromTexture:s->offscreen sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0, 0, 0)
                sourceSize:MTLSizeMake(width, height, 1) toBuffer:pixels destinationOffset:0
                destinationBytesPerRow:stride destinationBytesPerImage:stride * height];
            [blit endEncoding];
            result = complete(s, commands);
        }
        s->quality.output = output; s->asynchronous = asynchronous; s->profile_requested = profile;
        s->osd_opacity = controls; s->osd_text_opacity = notice; s->current = usual; s->trap = usual->trap;
        if (result < 0) return BW_FAILED;
        NSURL *place = [NSURL fileURLWithFileSystemRepresentation:folder isDirectory:YES relativeToURL:nil];
        NSString *file = [NSFileManager.defaultManager stringWithFileSystemRepresentation:name length:strlen(name)];
        BWMenuBar *menu = s->menu;
        if (!s->writer) s->writer = dispatch_queue_create("BulgaWatch.screenshots", DISPATCH_QUEUE_SERIAL);
        dispatch_async(s->writer, ^{
            NSData *data = [NSData dataWithBytesNoCopy:pixels.contents length:pixels.length freeWhenDone:NO];
            BOOL written = write_picture(data, width, height, stride, place, file);
            (void)pixels.length; // Keeps the buffer until here.
            dispatch_async(dispatch_get_main_queue(), ^{ [menu push:(BWEvent){BW_EVENT_SCREENSHOT_DONE, written, 0}]; });
        });
        return 0;
    }
}
