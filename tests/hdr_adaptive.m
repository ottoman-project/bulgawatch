#include "../native/window.m"
#include <assert.h>

static void close_to(double actual, double expected, double tolerance) {
    if (!isfinite(actual) || fabs(actual-expected) > tolerance) {
        fprintf(stderr,"actual %.9f expected %.9f tolerance %.9f\n",actual,expected,tolerance); abort();
    }
}
static double pq(double v) {
    double x=pow(fmax(0,fmin(100,v))/100,2610.0/16384);
    return pow((3424.0/4096+2413.0/128*x)/(1+2392.0/128*x),2523.0/32);
}
static double unpq(double v) {
    double x=pow(v,32.0/2523);
    return 100*pow(fmax(0,x-3424.0/4096)/(2413.0/128-2392.0/128*x),16384.0/2610);
}
static void read_float(BWWindowState *s, id<MTLTexture> texture, float out[4]) {
    id<MTLBuffer> buffer=[s->device newBufferWithLength:256 options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> commands=[s->queue commandBuffer];
    id<MTLBlitCommandEncoder> copy=[commands blitCommandEncoder];
    [copy copyFromTexture:texture sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(1,1,1) toBuffer:buffer destinationOffset:0 destinationBytesPerRow:256 destinationBytesPerImage:256];
    [copy endEncoding]; [commands commit]; [commands waitUntilCompleted];
    assert(commands.status == MTLCommandBufferStatusCompleted); memcpy(out,buffer.contents,16);
}
typedef struct HdrReference { double peak, sum, count; } HdrReference;
static HdrReference load_linear(BWWindowState *s, int width, int height, float base, int pattern) {
    if (s->linear.width != (NSUInteger)width || s->linear.height != (NSUInteger)height) {
        reset_hdr(s); s->hdr_levels=nil;
    }
    MTLTextureDescriptor *d=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float width:width height:height mipmapped:NO];
    d.usage=MTLTextureUsageShaderRead; d.storageMode=MTLStorageModeShared;
    s->linear=[s->device newTextureWithDescriptor:d]; assert(s->linear);
    __fp16 *data=calloc((size_t)width*height*4,sizeof *data); assert(data);
    HdrReference expected={.count=width*height};
    for (int i=0;i<width*height;++i) {
        float value=pattern==1 ? ((i%17)==0 ? 15.0f : base) : base;
        data[4*i]=value; data[4*i+1]=value; data[4*i+2]=value; data[4*i+3]=1;
        if (pattern==2) {
            data[4*i]=0; data[4*i+1]=i==width*height-1 ? 256 : 0; data[4*i+2]=0;
        } else if (pattern==3) {
            data[4*i]=(i%29)*.125f-2; data[4*i+1]=(i%43)*.25f-2; data[4*i+2]=(i%17)*.5f-2;
        }
        double luma=fmax(0,fmin(100,.2126*(double)data[4*i]+.7152*(double)data[4*i+1]+.0722*(double)data[4*i+2]));
        expected.peak=fmax(expected.peak,luma); expected.sum+=luma;
    }
    [s->linear replaceRegion:MTLRegionMake2D(0,0,width,height) mipmapLevel:0 withBytes:data bytesPerRow:width*8]; free(data);
    s->hdr_dirty=YES; return expected;
}
static void measure(BWWindowState *s, double pts) {
    s->source_pts=pts; s->frame_timing.speed=1;
    memset(s->trap.contents,0,sizeof(YugoTrapRecord)); profile_begin_frame(s);
    id<MTLCommandBuffer> commands=[s->queue commandBuffer]; assert(encode_hdr(s,commands)==0);
    int status=complete(s,commands); if (status) fprintf(stderr,"%s\n",bw_window_error()); assert(status==0);
}
static BWVideoFrame frame(uint16_t *y,uint16_t *uv,int width,int height,uint32_t transfer) {
    return (BWVideoFrame){.planes={(uint8_t *)y,(uint8_t *)uv,(uint8_t *)uv},.strides={width*2,width*2,width*2},.display_aspect=(double)width/height,
        .color={.width=width,.height=height,.chroma_width=width,.chroma_height=height,.sample_bytes=2,.sample_mask=1023,
        .subsample_x=1,.subsample_y=1,.luma_scale=1.0f/1023,.chroma_scale=1.0f/1023,.chroma_center=512,
        .kr=.2126f,.kb=.0722f,.transfer=transfer,.primaries=1}};
}
static void present(BWWindow *w,BWVideoFrame *f,double pts) {
    bw_window_frame_timing(w,pts,1,1,0); int result=bw_window_present(w,f);
    if (result) fprintf(stderr,"%s\n",bw_window_error()); assert(result==0);
}
static void drain(BWWindow *w) {
    id<MTLCommandBuffer> fence=[state(w)->queue commandBuffer]; [fence commit]; [fence waitUntilCompleted];
    while (bw_window_pending(w)) assert(bw_window_complete(w).kind>0);
}
static void extended_output(void) {
    BWQualityOptions q = {.strength=3, .radius=16, .percentile=90};
    BWWindow *w=bw_renderer_open(8,8); assert(w);
    assert(bw_window_quality(w,q)==0 && bw_window_hdr_adaptive(w,1)==0);
    BWWindowState *s=state(w); s->tone.hdr=1;
    // An odd pitch exercises the FP16 blit. Six percent of pixels are 1500
    // nits. The 90th percentile must still be in the 200 nit PQ bucket.
    load_linear(s,17,19,2,1); measure(s,1);
    float history[4]; read_float(s,s->hdr_history[s->hdr_index],history);
    close_to(history[0],unpq(ceil(pq(2)*256)/256),.006);
    load_linear(s,17,19,7,0); measure(s,2);
    read_float(s,s->hdr_history[s->hdr_index],history);
    close_to(history[0],7,.001);
    bw_window_close(w);

    w=bw_renderer_open(8,8); assert(w); s=state(w);
    s->offscreen=nil; s->layer=[CAMetalLayer layer]; s->layer.device=s->device;
    q.output=2; q.percentile=100;
    assert(bw_window_quality(w,q)==0 && s->layer.wantsExtendedDynamicRangeContent);
    assert(s->layer.pixelFormat==MTLPixelFormatRGBA16Float && s->layer.EDRMetadata);
    assert(CFEqual(CGColorSpaceGetName(s->layer.colorspace),kCGColorSpaceExtendedLinearSRGB));
    q.output=1;
    assert(bw_window_quality(w,q)==0 && !s->layer.wantsExtendedDynamicRangeContent && !s->layer.EDRMetadata);
    bw_window_close(w);

    uint16_t y[64],uv[64];
    for (int i=0;i<64;++i) { y[i]=(uint16_t)lround(pq(10)*1023); uv[i]=512; }
    BWVideoFrame f=frame(y,uv,8,8,16);
    for (int mode=1;mode<=2;++mode) {
        w=bw_renderer_open(8,8); assert(w); s=state(w);
        q.output=mode; q.percentile=100;
        assert(bw_window_quality(w,q)==0 && s->offscreen.pixelFormat==MTLPixelFormatRGBA16Float);
        assert(bw_window_render_plan(w,NULL,0,NULL, 0)==0);
        present(w,&f,1);
        __fp16 rgba[8]; float bytes[4]; read_float(s,s->offscreen,bytes); memcpy(rgba,bytes,sizeof rgba);
        for (int c=0;c<3;++c) close_to(rgba[c],mode==2 ? unpq((double)y[0]/1023) : 1,.02);
        close_to(rgba[3],1,0);
        assert(bw_window_quality(w,q)<0);
        bw_window_close(w);
    }
}
int main(void) { @autoreleasepool {
    extended_output();
    BWWindow *w=bw_renderer_open(8,8); assert(w); BWWindowState *s=state(w);
    assert(bw_window_hdr_adaptive(w,2)<0); assert(bw_window_hdr_adaptive(w,1)==0);
    s->tone.hdr=1; bw_window_profile(w,1);
    const int sizes[][2]={{1,1},{3,5},{4,4},{5,7},{15,16},{17,19},{257,33},{16384,1},{1,16384}};
    for (unsigned i=0;i<sizeof sizes/sizeof sizes[0];++i) for (int pattern=1;pattern<=3;++pattern) {
        HdrReference expected=load_linear(s,sizes[i][0],sizes[i][1],2,pattern); measure(s,1);
        float raw[4],history[4]; read_float(s,s->hdr_levels.lastObject,raw); read_float(s,s->hdr_history[s->hdr_index],history);
        close_to(raw[0],expected.peak,1e-4);
        close_to(raw[1],expected.sum,fmax(.005,expected.sum*3e-6)); close_to(raw[2],expected.count,0);
        close_to(history[0],fmax(1,expected.peak),1e-4); close_to(history[1],pq(expected.sum/expected.count),2e-4);
        close_to(bw_window_render_stats(w).source_peak,100*fmax(1,expected.peak),.1);
    }
    load_linear(s,17,19,10,NO); measure(s,2);
    load_linear(s,17,19,9,NO); measure(s,2.1);
    float value[4]; read_float(s,s->hdr_history[s->hdr_index],value);
    close_to(value[0],9+exp(-.1/.25),2e-4);
    load_linear(s,17,19,9.8f,NO); measure(s,2.2);
    read_float(s,s->hdr_history[s->hdr_index],value); close_to(value[0],(float)(__fp16)9.8f,2e-4);
    load_linear(s,17,19,0,NO); measure(s,2.3);
    read_float(s,s->hdr_history[s->hdr_index],value); close_to(value[0],1,0);
    load_linear(s,17,19,10,NO); measure(s,3);
    load_linear(s,17,19,9,NO); measure(s,3);
    read_float(s,s->hdr_history[s->hdr_index],value); close_to(value[0],9,1e-4);
    bw_window_close(w);

    w=bw_renderer_open(8,8); assert(w); s=state(w);
    BWRenderPass tone={.kind=2,.width=8,.height=8}; assert(bw_window_render_plan(w,&tone,1,NULL, 0)==0);
    video_Main_ToneParameters parameters={.peak=4000,.hdr=1}; bw_window_tone(w,&parameters,4);
    bw_window_hdr_adaptive(w,1); bw_window_profile(w,1);
    uint16_t y[64],uv[64]; for (int i=0;i<64;++i) { y[i]=(uint16_t)lround(pq(10)*1023); uv[i]=512; }
    BWVideoFrame f=frame(y,uv,8,8,16); present(w,&f,1);
    double expected=(float)(__fp16)unpq((double)y[0]/1023)*100;
    BWRenderStats stats=bw_window_render_stats(w); close_to(stats.source_peak,expected,1.5); assert(stats.peak_source==5);
    float pixel[4]; read_float(s,s->offscreen,pixel); const uint8_t *rgb=(const uint8_t *)pixel;
    assert(rgb[0]>=254 && rgb[1]>=254 && rgb[2]>=254 && rgb[3]==255);
    uint64_t passes=stats.video_passes,measurements=bw_window_pass_stats(w,49).invocations;
    for (int i=0;i<4;++i) assert(bw_window_redraw(w)==0);
    assert(bw_window_render_stats(w).video_passes==passes && bw_window_pass_stats(w,49).invocations==measurements);
    assert(bw_window_deband(w,1)==0 && bw_window_redraw(w)==0);
    assert(bw_window_pass_stats(w,49).invocations==measurements); bw_window_deband(w,0);
    bw_window_invalidate(w,1); assert(!s->hdr_history_valid && s->hdr_reported_peak==0);
    for (int i=0;i<64;++i) y[i]=512;
    f.color.transfer=18; present(w,&f,2);
    double h=(double)512/1023; double scene=(exp((h-.55991073)/.17883277)+.28466892)/12;
    close_to(bw_window_render_stats(w).source_peak,fmax(100,(float)(__fp16)(10*pow(scene,1.2))*100),.3);
    s->asynchronous=YES;
    id<MTLSharedEvent> gate=[s->device newSharedEvent]; id<MTLCommandBuffer> blocked=[s->queue commandBuffer];
    [blocked encodeWaitForEvent:gate value:1]; [blocked commit];
    f.color.transfer=16;
    for (int i=0;i<64;++i) y[i]=(uint16_t)lround(pq(10)*1023);
    present(w,&f,3);
    for (int i=0;i<64;++i) y[i]=(uint16_t)lround(pq(9)*1023);
    present(w,&f,3.1);
    assert(s->slots[0]->hdr_readback != s->slots[1]->hdr_readback);
    gate.signaledValue=1; drain(w);
    double high=(float)(__fp16)unpq((double)lround(pq(10)*1023)/1023);
    double low=(float)(__fp16)unpq((double)y[0]/1023);
    close_to(bw_window_render_stats(w).source_peak,100*(low+(high-low)*exp(-.1/.25)),1.5);
    double latest_peak=bw_window_render_stats(w).source_peak;
    assert(bw_window_redraw(w)==0); drain(w);
    close_to(bw_window_render_stats(w).source_peak,latest_peak,0);
    blocked=[s->queue commandBuffer]; [blocked encodeWaitForEvent:gate value:2]; [blocked commit];
    present(w,&f,3.2); bw_window_invalidate(w,1); gate.signaledValue=2; drain(w); assert(s->hdr_reported_peak==0);
    bw_window_hdr_adaptive(w,0); assert(!s->hdr_history[0] && !s->hdr_levels);
    parameters.hdr=0; bw_window_tone(w,&parameters,0); f.color.transfer=1;
    measurements=bw_window_pass_stats(w,49).invocations; present(w,&f,4); drain(w);
    assert(bw_window_pass_stats(w,49).invocations==measurements && bw_window_render_stats(w).peak_source==0);
    bw_window_close(w);
    puts("adaptive HDR: pixel reduction, temporal reference, PQ/HLG playback, cached redraw, seek and async ownership passed");
    return 0;
} }
