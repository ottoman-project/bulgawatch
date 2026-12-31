#include "../native/window.m"
#include <assert.h>

static id<MTLBuffer> read_rows(BWWindowState *s, id<MTLTexture> image, NSUInteger stride) {
    id<MTLBuffer> buffer = [s->device newBufferWithLength:stride*image.height options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> command = [s->queue commandBuffer];
    id<MTLBlitCommandEncoder> copy = [command blitCommandEncoder];
    [copy copyFromTexture:image sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0,0,0)
        sourceSize:MTLSizeMake(image.width,image.height,1) toBuffer:buffer destinationOffset:0
        destinationBytesPerRow:stride destinationBytesPerImage:stride*image.height];
    [copy endEncoding]; [command commit]; [command waitUntilCompleted];
    assert(command.status == MTLCommandBufferStatusCompleted);
    return buffer;
}
static id<MTLBuffer> read_image(BWWindowState *s, id<MTLTexture> image) {
    assert(image.width <= 32 && image.pixelFormat == MTLPixelFormatRGBA16Float);
    return read_rows(s,image,256);
}
static double channel(id<MTLBuffer> buffer, int x, int y, int c) {
    return ((const __fp16 *)buffer.contents)[128*y+4*x+c];
}
static BWVideoFrame frame(uint8_t *y, uint8_t *cb, uint8_t *cr) {
    return (BWVideoFrame){.planes={y,cb,cr}, .strides={8,4,4}, .display_aspect=1,
        .color={.width=8,.height=8,.chroma_width=4,.chroma_height=4,.sample_bytes=1,.sample_mask=255,
            .subsample_x=2,.subsample_y=2,.luma_scale=1.0f/255,.chroma_scale=1.0f/255,
            .chroma_center=128,.kr=.2126f,.kb=.0722f,.transfer=8,.primaries=1}};
}
static void check_chroma(void) {
    uint8_t y[64], cb[16], cr[16];
    memset(y, 96, sizeof y); memset(cb, 128, sizeof cb); memset(cr, 128, sizeof cr);
    for (int i=0;i<4;i++) cb[4*i+2]=160;
    BWVideoFrame f=frame(y,cb,cr);
    BWWindow *w=bw_renderer_open(8,8); assert(w);
    BWQualityOptions q={.strength=3,.radius=16,.cubic=1,.output=1,.percentile=100};
    assert(bw_window_quality(w,q)==0 && bw_window_render_plan(w,NULL,0,NULL, 0)==0);
    for (int d=0; d<2; ++d) {
        assert(bw_window_deband(w,d)==0 && bw_window_present(w,&f)==0);
        id<MTLBuffer> pixels=read_image(state(w),state(w)->offscreen);
        // Midpoint weights -1,9,9,-1 divided by 16, so Cb = 128 + 18.
        assert(fabs(channel(pixels,3,3,2)-(96+18*2*(1-.0722))/255)<.001);
        assert(fabs(channel(pixels,4,3,2)-(96+32*2*(1-.0722))/255)<.001);
    }
    bw_window_close(w);
}

static void check_deband_normalization(void) {
    const int depths[]={8,9,10,12,14,16};
    BWWindow *w=bw_renderer_open(256,256); assert(w);
    BWQualityOptions q={.radius=64,.output=1,.percentile=100};
    assert(bw_window_quality(w,q)==0 && bw_window_deband(w,1)==0);
    assert(bw_window_render_plan(w,NULL,0,NULL, 0)==0);
    uint8_t codes[65536*2];
    for (size_t d=0;d<sizeof depths/sizeof *depths;++d) {
        int mask=(1<<depths[d])-1, bytes=depths[d]==8 ? 1 : 2;
        for (int i=0;i<65536;++i) {
            codes[i*bytes]=i & 255;
            if (bytes==2) codes[i*bytes+1]=(i & mask)>>8;
        }
        BWVideoFrame f=frame(codes,codes,codes);
        f.strides[0]=f.strides[1]=f.strides[2]=256*bytes;
        f.color.width=f.color.height=f.color.chroma_width=f.color.chroma_height=256;
        f.color.subsample_x=f.color.subsample_y=1;
        f.color.sample_bytes=bytes; f.color.sample_mask=mask;
        f.color.luma_scale=f.color.chroma_scale=1.0f/mask;
        f.color.chroma_center=(mask+1)/2;
        assert(bw_window_present(w,&f)==0);
        BWWindowState *s=state(w);
        assert(!s->debanded[0] && s->debanded[1].pixelFormat==MTLPixelFormatR32Float);
        id<MTLBuffer> pixels=read_rows(s,s->debanded[1],256*sizeof(float));
        const float *actual=pixels.contents;
        for (int i=0;i<=mask;++i) assert(actual[i]==(float)((double)i/mask));
    }
    bw_window_close(w);
}
static double jinc(double x) { return x == 0 ? 1 : 2*j1(M_PI*x)/(M_PI*x); }
static double radial(double r) {
    double radius=3.238315484166236*.9812505837223707;
    return r >= radius ? 0 : jinc(r/.9812505837223707)*jinc(1.2196698912665045*r/radius);
}
static int edge(int i) { return i < 0 ? 0 : i > 7 ? 7 : i; }
static void check_upscale(int size) {
    uint8_t y[64], uv[16]; memset(uv,128,sizeof uv);
    for (int i=0;i<64;++i) y[i]=48+(i*23)%160;
    BWVideoFrame f=frame(y,uv,uv);
    BWWindow *w=bw_renderer_open(size,size); assert(w);
    BWQualityOptions q={.strength=3,.radius=16,.output=1,.percentile=100};
    assert(bw_window_quality(w,q)==0);
    float table[120]={0};
    int count=0;
    if (size==16) {
        double total=0;
        for (int j=-3;j<=3;++j) for (int i=-3;i<=3;++i) {
            double weight=radial(hypot(i-.25,j-.25));
            if (!weight) continue;
            table[count]=i; table[count+1]=j; table[count+2]=weight;
            total+=weight; count+=4;
        }
        assert(count==120);
        for (int i=2;i<count;i+=4) table[i]/=total;
    }
    BWRenderPass passes[]={{.kind=4,.width=8,.height=8},
        {.kind=size==16 ? 5 : 3,.width=size,.height=size,.antiring=.5f},
        {.kind=4,.axis=1,.width=size,.height=size}};
    if (count) assert(bw_window_render_plan(w,passes,3,table,count-1)<0);
    assert(bw_window_render_plan(w,passes,3,table,count)==0);
    assert(bw_window_present(w,&f)==0);
    BWWindowState *s=state(w);
    assert(s->inverse_sigmoid && s->render_textures.count==1 && !s->composition && !s->unpacked[0]);
    assert(bw_window_render_stats(w).video_passes==4);
    id<MTLBuffer> pixels=read_image(s,s->offscreen);
    assert(bw_window_hdr_adaptive(w,1)==0 && bw_window_redraw(w)==0);
    assert(!s->inverse_sigmoid && s->render_textures.count==2);
    id<MTLBuffer> fallback=read_image(s,s->offscreen);
    assert(bw_window_hdr_adaptive(w,0)==0 && bw_window_redraw(w)==0);
    assert(s->inverse_sigmoid && s->render_textures.count==1);
    const double low=1/(1+exp(3.75)), span=1-2*low;
    for (int row=0;row<size;++row) for (int col=0;col<size;++col) {
        double x=(col+.5)*8/size-.5, z=(row+.5)*8/size-.5;
        double sum=0, total=0, lo=1, hi=0;
        for (int j=-4;j<12;++j) for (int i=-4;i<12;++i) {
            double a=low+span*(__fp16)(y[8*edge(j)+edge(i)]/255.);
            double v=(__fp16)(.5+log(a/(1-a))/7.5);
            double weight=radial(hypot(i-x,j-z));
            sum+=weight*v; total+=weight;
            if ((i==floor(x) || i==floor(x)+1) && (j==floor(z) || j==floor(z)+1)) {
                lo=fmin(lo,v); hi=fmax(hi,v);
            }
        }
        double interpolated=sum/total;
        double value=(__fp16)(.5*(interpolated+fmin(hi,fmax(lo,interpolated))));
        double expected=(1/(1+exp(7.5*(.5-value)))-low)/span;
        double actual=channel(pixels,col,row,0);
        assert(fabs(actual-expected)<.003);
        assert(fabs(actual-channel(fallback,col,row,0))<.001);
    }
    bw_window_close(w);
}

static void check_mixed_axes(void) {
    uint8_t y[64], uv[16]; memset(uv,128,sizeof uv);
    for (int i=0;i<64;++i) y[i]=32+(i*29)%192;
    BWVideoFrame f=frame(y,uv,uv);
    f.display_aspect=.25;
    BWWindow *w=bw_renderer_open(4,16); assert(w);
    BWWindowState *s=state(w);
    BWQualityOptions q={.strength=3,.radius=16,.output=1,.percentile=100};
    assert(bw_window_quality(w,q)==0);
    int32_t indices[40]; float weights[40], rows[20*4]={0};
    for (int i=0;i<20;++i) {
        double center=i<4 ? 2*i+.5 : (i-4+.5)*.5-.5;
        int j=floor(center);
        indices[2*i]=edge(j); indices[2*i+1]=edge(j+1);
        weights[2*i+1]=center-j; weights[2*i]=1-weights[2*i+1];
        rows[4*i]=j; rows[4*i+1]=weights[2*i]; rows[4*i+2]=weights[2*i+1];
    }
    const double low=1/(1+exp(3.75)), span=1-2*low;
    float compact[24] = { [5]=.5f, [6]=.5f, [14]=.25f, [15]=.75f, [20]=.75f, [21]=.25f };
    const int kinds[] = {0, 1, 6};
    for (int k=0;k<3;++k) {
        int kind=kinds[k];
        BWRenderPass passes[]={{.kind=kind,.width=4,.height=8,.taps=3}, {.kind=4,.width=4,.height=8},
            {.kind=kind,.axis=1,.width=4,.height=16,.row_offset=kind==6 ? 12 : 16,.taps=3},
            {.kind=4,.axis=1,.width=4,.height=16}};
        if (kind==6) {
            assert(bw_window_render_plan(w,passes,4,compact,23)<0);
            assert(bw_window_render_plan(w,passes,4,compact,24)==0);
        } else {
            assert(kind!=1 || bw_window_render_plan(w,passes,4,rows,79)<0);
            assert(bw_window_render_plan(w,passes,4,rows,80)==0);
        }
        assert(bw_window_present(w,&f)==0 && !s->inverse_sigmoid && s->render_textures.count==2);
        id<MTLBuffer> pixels=read_image(s,s->offscreen);
        for (int j=0;j<16;++j) for (int i=0;i<4;++i) {
            double result=0;
            for (int k=0;k<2;++k) {
                int tap=2*(4+j)+k, base=8*indices[tap]+2*i;
                double a=(__fp16)(y[base]/255.), b=(__fp16)(y[base+1]/255.);
                double p=low+span*(__fp16)((a+b)*.5);
                result+=weights[tap]*(__fp16)(.5+log(p/(1-p))/7.5);
            }
            double expected=(1/(1+exp(7.5*(.5-(__fp16)result)))-low)/span;
            assert(fabs(channel(pixels,i,j,0)-expected)<.003);
        }
    }
    bw_window_close(w);
}
static void check_composition(void) {
    uint8_t y[64], uv[16], mask=255;
    memset(y,128,sizeof y); memset(uv,128,sizeof uv);
    BWVideoFrame f=frame(y,uv,uv);
    BWWindow *w=bw_renderer_open(8,8); assert(w);
    BWWindowState *s=state(w);
    BWQualityOptions q={.strength=3,.radius=16,.output=1,.percentile=100};
    assert(bw_window_quality(w,q)==0 && bw_window_render_plan(w,NULL,0,NULL, 0)==0);
    assert(bw_window_present(w,&f)==0 && !s->composition);
    BWOverlayImage overlay={.mask=&mask,.width=1,.height=1,.stride=1,.color=0xff000000};
    assert(bw_window_overlay(w,&overlay,1,8,8)==0 && bw_window_redraw(w)==0 && s->composition);
    assert(channel(read_image(s,s->offscreen),0,0,0)==1);
    assert(bw_window_overlay(w,NULL,0,8,8)==0 && bw_window_redraw(w)==0 && !s->composition);
    assert(fabs(channel(read_image(s,s->offscreen),0,0,0)-128./255)<.001);
    f.display_aspect=2;
    assert(bw_window_present(w,&f)==0 && s->composition);
    id<MTLBuffer> letterbox=read_image(s,s->offscreen);
    assert(channel(letterbox,0,0,0)==0 && fabs(channel(letterbox,0,2,0)-128./255)<.001);
    bw_window_close(w);
}
int main(void) { @autoreleasepool {
    check_chroma();
    check_deband_normalization();
    check_upscale(13);
    check_upscale(16);
    check_mixed_axes();
    check_composition();
    puts("Bicubic chroma, sigmoid and EWA LanczosSharp Metal reference checks passed");
    return 0;
} }
