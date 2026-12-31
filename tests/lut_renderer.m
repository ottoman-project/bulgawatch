#include "../native/window.m"
#include <assert.h>

static double clamp(double x) { return fmax(0, fmin(1, x)); }
static double encode(double x) { x=clamp(x); return x<=.0031308 ? 12.92*x : 1.055*pow(x,1/2.4)-.055; }
static double decode(double x) { x=clamp(x); return x<=.04045 ? x/12.92 : pow((x+.055)/1.055,2.4); }
static void close_to(double actual,double expected,double tolerance) {
    if (!isfinite(actual) || fabs(actual-expected)>tolerance) { fprintf(stderr,"LUT actual %.9f expected %.9f\n",actual,expected); abort(); }
}
static float *table(int n,int identity) {
    float *v=malloc((size_t)n*n*n*16); assert(v);
    for (int b=0;b<n;++b) for (int g=0;g<n;++g) for (int r=0;r<n;++r) {
        double x=(double)r/(n-1),y=(double)g/(n-1),z=(double)b/(n-1); size_t i=4*(r+n*g+n*n*b);
        v[i]=identity ? x : z*z*.8+x*y*.3-.05;
        v[i+1]=identity ? y : x*x*.9+y*z*.4;
        v[i+2]=identity ? z : y*y*.7+z*x*.5+.02; v[i+3]=1;
    }
    return v;
}
static void reference(const float *v,int n,const __fp16 *input,video_Main_LutParameters p,double out[3]) {
    double low[]={p.red_min,p.green_min,p.blue_min},scale[]={p.red_scale,p.green_scale,p.blue_scale};
    double f[3]; int index[3],order[]={0,1,2};
    for (int c=0;c<3;++c) {
        double x=clamp(((p.linear ? input[c] : encode(input[c]))-low[c])*scale[c])*(n-1);
        index[c]=(int)fmin(floor(x),n-2); f[c]=x-index[c];
    }
    for (int i=0;i<2;++i) for (int j=i+1;j<3;++j) if (f[order[j]]>f[order[i]]) { int t=order[i];order[i]=order[j];order[j]=t; }
    for (int c=0;c<3;++c) out[c]=0;
    for (int vertex=0;vertex<4;++vertex) {
        double weight=vertex==0 ? 1-f[order[0]] : vertex==3 ? f[order[2]] : f[order[vertex-1]]-f[order[vertex]];
        size_t offset=4*(index[0]+n*index[1]+n*n*index[2]);
        for (int c=0;c<3;++c) out[c]+=weight*v[offset+c];
        if (vertex<3) ++index[order[vertex]];
    }
    for (int c=0;c<3;++c) out[c]=input[c]+((p.linear ? clamp(out[c]) : decode(out[c]))-input[c])*p.strength;
}
static id<MTLBuffer> read_pixels(BWWindowState *s,id<MTLTexture> t,int bytes) {
    NSUInteger stride=(t.width*bytes+255)&~255;
    id<MTLBuffer> b=[s->device newBufferWithLength:stride*t.height options:MTLResourceStorageModeShared]; assert(b);
    id<MTLCommandBuffer> command=[s->queue commandBuffer]; id<MTLBlitCommandEncoder> copy=[command blitCommandEncoder];
    [copy copyFromTexture:t sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0) sourceSize:MTLSizeMake(t.width,t.height,1)
        toBuffer:b destinationOffset:0 destinationBytesPerRow:stride destinationBytesPerImage:stride*t.height];
    [copy endEncoding]; [command commit]; [command waitUntilCompleted]; assert(command.status==MTLCommandBufferStatusCompleted); return b;
}
static void drain(BWWindow *w) {
    id<MTLCommandBuffer> fence=[state(w)->queue commandBuffer]; [fence commit]; [fence waitUntilCompleted];
    while (bw_window_pending(w)) assert(bw_window_complete(w).kind>0);
}
static void numeric(void) {
    BWWindow *w=bw_renderer_open(256,1); assert(w); BWWindowState *s=state(w);
    assert(bw_window_render_plan(w,NULL,0,NULL, 0)==0);
    __fp16 input[256*4];
    for (int i=0;i<256;++i) {
        input[4*i]=(i%17)/16.0f; input[4*i+1]=((i*13)%29)/28.0f; input[4*i+2]=((i*23)%31)/30.0f; input[4*i+3]=.75f;
    }
    for (int i=0;i<3;++i) for (int c=0;c<3;++c) input[4*i+c]=(float[]){0,1,.5}[i];
    input[12]=-.25; input[13]=1.5; input[14]=.5;
    MTLTextureDescriptor *d=[MTLTextureDescriptor texture2DDescriptorWithPixelFormat:MTLPixelFormatRGBA16Float width:256 height:1 mipmapped:NO];
    d.usage=MTLTextureUsageShaderRead; d.storageMode=MTLStorageModeShared;
    s->linear=[s->device newTextureWithDescriptor:d]; assert(s->linear);
    [s->linear replaceRegion:MTLRegionMake2D(0,0,256,1) mipmapLevel:0 withBytes:input bytesPerRow:256*8];
    int cases=0; const int sizes[]={2,3,17,33,65};
    for (int size=0;size<5;++size) for (int linear=0;linear<2;++linear) for (int domain=0;domain<2;++domain) for (int identity=0;identity<2;++identity) {
        int n=sizes[size]; float *v=table(n,identity);
        video_Main_LutParameters p={.red_scale=domain ? 1.25f : 1,.green_scale=domain ? .8f : 1,.blue_scale=domain ? 2 : 1,
            .red_min=domain ? -.1f : 0,.green_min=domain ? .15f : 0,.blue_min=domain ? .2f : 0,.linear=linear,.strength=identity ? 1 : .37f};
        assert(bw_window_lut(w,v,n,p)==0);
        profile_begin_frame(s); id<MTLCommandBuffer> command=[s->queue commandBuffer]; assert(encode_video(s,command)==0);
        assert(complete(s,command)==0); id<MTLBuffer> result=read_pixels(s,s->lut_output,8); const __fp16 *actual=result.contents;
        for (int i=0;i<256;++i) { double expected[3]; reference(v,n,input+4*i,p,expected);
            for (int c=0;c<3;++c) close_to(actual[4*i+c],expected[c],.0012);
            close_to(actual[4*i+3],.75,0);
        }
        free(v); ++cases;
    }
    printf("PASS LUT GPU reference: %d cases, %d RGB comparisons\n",cases,cases*256*3); bw_window_close(w);
}
static void scheduling(void) {
    BWWindow *w=bw_renderer_open(8,8); assert(w); BWWindowState *s=state(w);
    assert(bw_window_render_plan(w,NULL,0,NULL, 0)==0 && bw_window_dither(w,0)==0);
    float *v=table(2,1); for (int i=0;i<8;++i) for (int c=0;c<3;++c) v[4*i+c]=1-v[4*i+c];
    video_Main_LutParameters p={.red_scale=1,.green_scale=1,.blue_scale=1,.linear=1,.strength=1};
    assert(bw_window_lut(w,v,2,p)==0); assert(bw_window_lut(w,v,1,p)<0);
    assert(bw_window_lut_settings(w,2,1)<0 && bw_window_lut_settings(w,1,NAN)<0);
    uint8_t y[64],uv[64]; memset(y,64,64); memset(uv,128,64);
    BWVideoFrame f={.planes={y,uv,uv},.strides={8,8,8},.display_aspect=1,.color={.width=8,.height=8,.chroma_width=8,.chroma_height=8,
        .sample_bytes=1,.sample_mask=255,.subsample_x=1,.subsample_y=1,.luma_scale=1.0f/255,.chroma_scale=1.0f/255,.chroma_center=128,.kr=.2126f,.kb=.0722f,.transfer=8,.primaries=1}};
    assert(bw_window_present(w,&f)==0); uint64_t passes=bw_window_render_stats(w).video_passes;
    assert(bw_window_redraw(w)==0 && bw_window_render_stats(w).video_passes==passes);
    const uint8_t *pixel=read_pixels(s,s->offscreen,4).contents; close_to(pixel[0]/255.0,encode(1-64.0/255),.005);
    assert(bw_window_lut_settings(w,0,1)==0 && bw_window_redraw(w)==0);
    pixel=read_pixels(s,s->offscreen,4).contents; close_to(pixel[0]/255.0,encode(64.0/255),.005);
    assert(bw_window_lut_settings(w,1,0)==0 && bw_window_redraw(w)==0);
    pixel=read_pixels(s,s->offscreen,4).contents; close_to(pixel[0]/255.0,encode(64.0/255),.005);
    assert(bw_window_render_stats(w).video_passes==passes);
    assert(bw_window_lut_settings(w,1,.5)==0 && bw_window_redraw(w)==0);
    pixel=read_pixels(s,s->offscreen,4).contents; close_to(pixel[0]/255.0,encode(.5),.005);
    BWRenderPass scale={.kind=0,.width=4,.height=4}; assert(bw_window_render_plan(w,&scale,1,NULL, 0)==0 && bw_window_redraw(w)==0);
    assert(s->lut_output.width==4 && s->lut_output.height==4);
    uint8_t mask[64];memset(mask,255,64); BWOverlayImage overlay={.mask=mask,.width=8,.height=8,.stride=8,.color=0xff000000};
    assert(bw_window_overlay(w,&overlay,1,8,8)==0 && bw_window_redraw(w)==0);
    pixel=read_pixels(s,s->offscreen,4).contents; assert(pixel[2]==255 && pixel[1]==0 && pixel[0]==0);
    s->asynchronous=YES; id<MTLTexture> old=s->lut_table;
    assert(bw_window_present(w,&f)==0); assert([s->slots[s->head]->resources containsObject:old]);
    assert(bw_window_lut(w,v,2,p)==0 && s->lut_table!=old);
    assert(bw_window_redraw(w)==0); drain(w);
    bw_window_invalidate(w,1); assert(!s->lut_output && s->lut_table);
    assert(bw_window_present(w,&f)==0); drain(w); assert(s->lut_output.width==4);
    free(v); bw_window_close(w); puts("PASS LUT scheduling, bypass, cached redraw, resize, overlays and queued resources");
}
int main(void) { @autoreleasepool { numeric(); scheduling(); } return 0; }
