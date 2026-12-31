#include "../native/window.m"
#include <assert.h>
#include <unistd.h>

static BWWindow *open_test(void) {
    BWWindow *w = bw_renderer_open(8, 8); assert(w);
    assert(bw_window_render_plan(w, NULL, 0, NULL, 0) == 0);
    assert(bw_window_dither(w, 0) == 0);
    return w;
}
static BWVideoFrame picture(uint8_t *y, uint8_t *uv) {
    return (BWVideoFrame){.planes={y,uv,uv}, .strides={8,8,8}, .display_aspect=1,
        .color={.width=8,.height=8,.chroma_width=8,.chroma_height=8,.sample_bytes=1,.sample_mask=255,
            .subsample_x=1,.subsample_y=1,.luma_scale=1.0f/255,.chroma_scale=1.0f/255,
            .chroma_center=128,.kr=.2126f,.kb=.0722f,.transfer=8,.primaries=1}};
}
static id<MTLBuffer> copy_pixels(BWWindow *w) {
    BWWindowState *s=state(w);
    id<MTLBuffer> buffer=[s->device newBufferWithLength:256*s->offscreen.height options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> commands=[s->queue commandBuffer];
    id<MTLBlitCommandEncoder> copy=[commands blitCommandEncoder];
    [copy copyFromTexture:s->offscreen sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(s->offscreen.width,s->offscreen.height,1) toBuffer:buffer destinationOffset:0
        destinationBytesPerRow:256 destinationBytesPerImage:256*s->offscreen.height];
    [copy endEncoding]; [commands commit]; return buffer;
}
static void drain(BWWindow *w) {
    BWWindowState *s=state(w); id<MTLCommandBuffer> fence=[s->queue commandBuffer];
    [fence commit]; [fence waitUntilCompleted]; assert(fence.status == MTLCommandBufferStatusCompleted);
    while (bw_window_pending(w)) assert(bw_window_complete(w).kind > 0);
}
static int encoded(double x) {
    x=fmax(0,fmin(1,x));
    return (int)floor(255*(x<=.0031308 ? 12.92*x : 1.055*pow(x,1/2.4)-.055)+.5);
}
static void gray(id<MTLBuffer> pixels, double expected) {
    const uint8_t *p=(const uint8_t *)pixels.contents+4*256+4*4;
    for (int c=0;c<3;++c) assert(abs((int)p[c]-encoded(expected)) <= 1);
    assert(p[3] == 255);
}
static void package_copy(const char *source, NSString *target) {
    NSData *data=[NSData dataWithContentsOfFile:@(source)]; assert(data);
    assert([data writeToFile:target options:NSDataWritingAtomic error:nil]);
}
static int reload_result(BWWindow *w) {
    double deadline=CACurrentMediaTime()+10;
    for (;;) {
        int result=bw_window_shader_poll(w); if (result) return result;
        assert(CACurrentMediaTime()<deadline); usleep(1000);
    }
}
static void controls(const char **argv) {
    NSString *directory=[NSTemporaryDirectory() stringByAppendingPathComponent:NSUUID.UUID.UUIDString];
    assert([[NSFileManager defaultManager] createDirectoryAtPath:directory withIntermediateDirectories:YES attributes:nil error:nil]);
    NSString *a=[directory stringByAppendingPathComponent:@"first.bulgashader"];
    NSString *b=[directory stringByAppendingPathComponent:@"second.bulgashader"];
    package_copy(argv[2],a); package_copy(argv[2],b);
    uint8_t y[64],uv[64]; memset(y,128,64); memset(uv,128,64); BWVideoFrame frame=picture(y,uv);
    BWWindow *w=open_test(); assert(bw_window_shader_toggle(w)==0 && bw_window_shader_reload(w)==0 && bw_window_shader_poll(w)==0);
    assert(bw_window_shader(w,a.UTF8String,.5,0,0,0)==0 && bw_window_shader(w,b.UTF8String,.25,0,0,0)==0);
    assert(bw_window_present(w,&frame)==0); id<MTLBuffer> pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255*.125);
    float lut[32];
    for (int i=0;i<8;++i) { lut[4*i]=1-(i&1); lut[4*i+1]=1-((i>>1)&1); lut[4*i+2]=1-((i>>2)&1); lut[4*i+3]=1; }
    video_Main_LutParameters lp={.red_scale=1,.green_scale=1,.blue_scale=1,.linear=1,.strength=1};
    assert(bw_window_lut(w,lut,2,lp)==0 && bw_window_redraw(w)==0);
    pixels=copy_pixels(w); drain(w); gray(pixels,1-128.0/255*.125);
    assert(bw_window_lut_settings(w,0,1)==0 && bw_window_redraw(w)==0);
    assert(bw_window_shader_toggle(w)==2 && bw_window_redraw(w)==0);
    pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255);
    uint64_t passes=bw_window_render_stats(w).video_passes;
    assert(bw_window_redraw(w)==0 && bw_window_render_stats(w).video_passes==passes);
    BWRenderPass scale={.kind=0,.width=4,.height=4}; assert(bw_window_render_plan(w,&scale,1,NULL, 0)==0);
    assert(bw_window_redraw(w)==0); pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255);
    assert(bw_window_shader_toggle(w)==1 && bw_window_redraw(w)==0);
    pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255*.125); assert(state(w)->hook_textures[0].width==4);
    NSArray *original=[state(w)->hooks copy]; package_copy(argv[1],a);
    assert([[@"broken" dataUsingEncoding:NSUTF8StringEncoding] writeToFile:b options:NSDataWritingAtomic error:nil]);
    passes=bw_window_render_stats(w).video_passes;
    assert(bw_window_shader_reload(w)==1 && bw_window_shader_reload(w)==2);
    assert(reload_result(w)==-1 && strstr(bw_window_error(),"second.bulgashader"));
    assert(state(w)->hooks[0]==original[0] && state(w)->hooks[1]==original[1]);
    assert(bw_window_redraw(w)==0 && bw_window_render_stats(w).video_passes==passes);
    pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255*.125);
    package_copy(argv[2],b); assert(bw_window_shader_reload(w)==1 && reload_result(w)==1);
    assert(state(w)->hooks[0].parameters.p0==.5 && state(w)->hooks[1].parameters.p0==.25);
    assert(bw_window_redraw(w)==0); pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255*.25);
    package_copy(argv[3],a); package_copy(argv[1],b);
    assert(bw_window_shader_reload(w)==1 && bw_window_shader_toggle(w)==2 && reload_result(w)==1);
    assert(!state(w)->hooks_enabled && bw_window_redraw(w)==0); pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255);
    assert(bw_window_shader_toggle(w)==1 && bw_window_redraw(w)==0); pixels=copy_pixels(w); drain(w); gray(pixels,1-128.0/255);
    BWWindowState *s=state(w); s->asynchronous=YES;
    id<MTLSharedEvent> gate=[s->device newSharedEvent]; id<MTLCommandBuffer> blocked=[s->queue commandBuffer];
    [blocked encodeWaitForEvent:gate value:1]; [blocked commit];
    memset(y,64,64); assert(bw_window_present(w,&frame)==0); id<MTLBuffer> first=copy_pixels(w);
    package_copy(argv[2],a); assert(bw_window_shader_reload(w)==1 && reload_result(w)==1);
    memset(y,192,64); assert(bw_window_present(w,&frame)==0); id<MTLBuffer> second=copy_pixels(w);
    assert([s->slots[0]->hook_owners[0].name isEqual:@"invert"] && [s->slots[1]->hook_owners[0].name isEqual:@"exposure"]);
    gate.signaledValue=1; drain(w); gray(first,1-64.0/255); gray(second,192.0/255*.5); bw_window_close(w);
    package_copy(argv[5],a); w=open_test(); assert(bw_window_shader(w,a.UTF8String,-1,0,0,0)==0);
    s=state(w); s->asynchronous=YES; gate=[s->device newSharedEvent]; blocked=[s->queue commandBuffer];
    [blocked encodeWaitForEvent:gate value:1]; [blocked commit]; assert(bw_window_present(w,&frame)==0);
    package_copy(argv[2],a); assert(bw_window_shader_reload(w)==1 && reload_result(w)==1); gate.signaledValue=1;
    id<MTLCommandBuffer> fence=[s->queue commandBuffer]; [fence commit]; [fence waitUntilCompleted];
    assert(bw_window_complete(w).kind==-1 && strstr(bw_window_error(),"trap.yugo")); bw_window_close(w);
    w=open_test(); assert(bw_window_shader(w,a.UTF8String,1,0,0,0)==0 && bw_window_shader_reload(w)==1);
    BWShaderReload *job=state(w)->shader_reload; [job->lock lock];
    double started=CACurrentMediaTime(); bw_window_close(w); assert(CACurrentMediaTime()-started<.5); [job->lock unlock];
    for (;;) { [job->lock lock]; BOOL done=job->finished; [job->lock unlock]; if (done) break; assert(CACurrentMediaTime()-started<10); usleep(1000); }
    assert([[NSFileManager defaultManager] removeItemAtPath:directory error:nil]);
    puts("live shader controls: cached bypass, resize, atomic reload, parameter preservation, pending frames, trap ownership and close passed");
}
int main(int argc, const char **argv) {
    @autoreleasepool {
        assert(argc >= 10);
        uint8_t y[64], uv[64]; memset(y,128,64); memset(uv,128,64);
        BWVideoFrame frame=picture(y,uv);
        BWWindow *w=open_test();
        assert(bw_window_shader(w,argv[3],1,0,0,0)==0);
        assert(bw_window_shader(w,argv[9],.25,0,0,0)==0);
        assert(bw_window_shader(w,argv[8],.5,0,0,0)==0);
        assert(bw_window_shader(w,argv[7],.5,0,0,0)==0);
        BWRenderPass resized={.kind=0,.width=5,.height=5};
        assert(bw_window_render_plan(w,&resized,1,NULL, 0)==0);
        assert(bw_window_present(w,&frame)==0);
        assert(state(w)->hook_textures[0].width==8 && state(w)->hook_textures[1].width==5);
        double mixed=128.0/255*.75;
        id<MTLBuffer> staged=copy_pixels(w); drain(w); gray(staged,.75*(1-mixed)+.25*mixed);
        uint64_t cached=bw_window_render_stats(w).video_passes;
        assert(bw_window_redraw(w)==0 && bw_window_render_stats(w).video_passes==cached);
        assert(bw_window_shader_reload(w)==1 && reload_result(w)==1);
        assert(bw_window_redraw(w)==0); staged=copy_pixels(w); drain(w); gray(staged,.75*(1-mixed)+.25*mixed);
        assert(bw_window_shader_toggle(w)==2 && bw_window_redraw(w)==0);
        staged=copy_pixels(w); drain(w); gray(staged,128.0/255);
        bw_window_close(w);
        w=open_test();
        for (int i=10;i<argc;++i) assert(bw_window_shader(w,argv[i],1,0,0,0) < 0);
        for (int i=0;i<8;++i) assert(bw_window_shader(w,argv[1],1,0,0,0) == 0);
        assert(bw_window_shader(w,argv[1],1,0,0,0) < 0);
        assert(bw_window_profile(w,1) >= 0);
        assert(bw_window_present(w,&frame) == 0);
        id<MTLBuffer> pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255);
        for (int i=41;i<49;++i) assert(bw_window_pass_stats(w,i).invocations == 1);
        for (int row=0;row<8;++row) for (int col=0;col<8;++col) y[row*8+col]=(uint8_t)(32+row*20+col*3);
        assert(bw_window_present(w,&frame)==0); pixels=copy_pixels(w); drain(w);
        for (int row=0;row<8;++row) for (int col=0;col<8;++col) {
            const uint8_t *p=(const uint8_t *)pixels.contents+row*256+col*4;
            for (int c=0;c<3;++c) assert(abs((int)p[c]-encoded(y[row*8+col]/255.0))<=1);
        }
        uint64_t before=bw_window_render_stats(w).video_passes;
        assert(bw_window_redraw(w) == 0 && bw_window_render_stats(w).video_passes == before);
        assert(bw_window_shader(w,argv[1],1,0,0,0) < 0); bw_window_close(w);
        memset(y,128,64);
        w=open_test(); assert(bw_window_shader(w,argv[6],.5,1,0,0)==0);
        assert(bw_window_present(w,&frame)==0); pixels=copy_pixels(w); drain(w); gray(pixels,128.0/255); bw_window_close(w);
        w=open_test(); assert(bw_window_shader(w,argv[2],.5,0,0,0) == 0);
        assert(bw_window_shader(w,argv[3],1,0,0,0) == 0);
        assert(bw_window_present(w,&frame) == 0); pixels=copy_pixels(w); drain(w); gray(pixels,1-(128.0/255)*.5);
        bw_window_close(w);
        w=open_test(); assert(bw_window_shader(w,argv[2],0,0,0,0) == 0);
        uint8_t mask[64]; memset(mask,255,64);
        BWOverlayImage overlay={.mask=mask,.width=8,.height=8,.stride=8,.color=0xffffff00};
        assert(bw_window_overlay(w,&overlay,1,8,8) == 0);
        assert(bw_window_present(w,&frame) == 0); pixels=copy_pixels(w); drain(w); gray(pixels,1);
        bw_window_close(w);
        w=open_test(); assert(bw_window_shader(w,argv[4],1,.3,0,0) == 0);
        bw_window_frame_timing(w,2.5,1,1,0); assert(bw_window_present(w,&frame) == 0);
        pixels=copy_pixels(w); drain(w);
        uint8_t expected[4]; memcpy(expected,(uint8_t *)pixels.contents+4*256+16,4);
        assert(abs(expected[2]-encoded(.25)) <= 1 && abs(expected[1]-encoded(.1)) <= 1 && abs(expected[0]-encoded(.3)) <= 1);
        bw_window_frame_timing(w,9,1,1,1); assert(bw_window_redraw(w) == 0);
        pixels=copy_pixels(w); drain(w); assert(!memcmp(expected,(uint8_t *)pixels.contents+4*256+16,4));
        BWRenderPass scale={.kind=0,.width=4,.height=4};
        assert(bw_window_render_plan(w,&scale,1,NULL, 0) == 0);
        assert(bw_window_redraw(w) == 0); pixels=copy_pixels(w); drain(w);
        assert(state(w)->hook_textures[0].width == 4);
        assert(!memcmp(expected,(uint8_t *)pixels.contents+4*256+16,4)); bw_window_close(w);
        w=open_test(); assert(bw_window_shader(w,argv[2],.5,0,0,0) == 0);
        BWWindowState *s=state(w); s->asynchronous=YES;
        id<MTLSharedEvent> gate=[s->device newSharedEvent];
        id<MTLCommandBuffer> blocked=[s->queue commandBuffer]; [blocked encodeWaitForEvent:gate value:1]; [blocked commit];
        memset(y,64,64); assert(bw_window_present(w,&frame) == 0); id<MTLBuffer> first=copy_pixels(w);
        memset(y,192,64); assert(bw_window_present(w,&frame) == 0); id<MTLBuffer> second=copy_pixels(w);
        assert(s->slots[0]->hook_traps[0] != s->slots[1]->hook_traps[0]);
        bw_window_invalidate(w,1); gate.signaledValue=1; drain(w);
        gray(first,(64.0/255)*.5); gray(second,(192.0/255)*.5); bw_window_close(w);
        w=open_test(); assert(bw_window_shader(w,argv[5],-1,0,0,0) == 0);
        assert(bw_window_present(w,&frame) < 0 && strstr(bw_window_error(),"trap.yugo")); bw_window_close(w);
        controls(argv);
        puts("native Yugo hooks: identity, chain order, parameters, overlays, cached redraw, resize, async ownership, traps and invalid packages passed");
    }
    return 0;
}
