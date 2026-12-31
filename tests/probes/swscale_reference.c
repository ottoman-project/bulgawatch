#include <inttypes.h>
#include <libavutil/imgutils.h>
#include <libavutil/opt.h>
#include <libavutil/pixdesc.h>
#include <libswscale/swscale.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) exit(1);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static AVFrame *frame(const char *name, int width, int height) {
    AVFrame *f = av_frame_alloc();
    if (!f || (f->format = av_get_pix_fmt(name)) < 0) return NULL;
    f->width = width;
    f->height = height;
    return av_frame_get_buffer(f, 64) < 0 ? NULL : f;
}
static int full_range(const AVFrame *f) {
    const AVPixFmtDescriptor *d = av_pix_fmt_desc_get(f->format);
    return (d->flags & AV_PIX_FMT_FLAG_RGB) != 0;
}
int main(int argc, char **argv) {
    static const struct { const char *name; int flag; } filters[] = {
        {"nearest", SWS_POINT}, {"bilinear", SWS_BILINEAR}, {"bicubic", SWS_BICUBIC},
        {"area", SWS_AREA}, {"lanczos", SWS_LANCZOS}, {"spline", SWS_SPLINE}, {"gaussian", SWS_GAUSS}};
    if (argc != 10 && argc != 12) return 2;
    int flags = -1, threads = atoi(argv[8]), runs = atoi(argv[9]);
    for (size_t i = 0; i < sizeof filters / sizeof *filters; i++)
        if (!strcmp(argv[7], filters[i].name)) flags = filters[i].flag;
    AVFrame *in = frame(argv[1], atoi(argv[2]), atoi(argv[3]));
    AVFrame *out = frame(argv[4], atoi(argv[5]), atoi(argv[6]));
    if (flags < 0 || threads < 1 || runs < 1 || !in || !out) return 2;
    int size = av_image_get_buffer_size(in->format, in->width, in->height, 1);
    int out_size = av_image_get_buffer_size(out->format, out->width, out->height, 1);
    uint8_t *bytes = malloc((size_t)size), *result = malloc((size_t)out_size);
    if (!bytes || !result) return 1;
    if (argc == 12) {
        FILE *f = fopen(argv[10], "rb");
        if (!f || fread(bytes, 1, (size_t)size, f) != (size_t)size) return 1;
        fclose(f);
    } else {
        int deep = av_pix_fmt_desc_get(in->format)->comp[0].depth > 8;
        for (int i = 0; i < size; i++) bytes[i] = deep && i % 2 ? i / 997 % 4 : (uint8_t)(i * 7 + i / 997);
    }
    uint8_t *planes[4];
    int strides[4];
    av_image_fill_arrays(planes, strides, bytes, in->format, in->width, in->height, 1);
    av_image_copy(in->data, in->linesize, (const uint8_t **)planes, strides, in->format, in->width, in->height);
    SwsContext *s = sws_alloc_context();
    if (!s) return 1;
    av_opt_set_int(s, "srcw", in->width, 0);
    av_opt_set_int(s, "srch", in->height, 0);
    av_opt_set_int(s, "src_format", in->format, 0);
    av_opt_set_int(s, "dstw", out->width, 0);
    av_opt_set_int(s, "dsth", out->height, 0);
    av_opt_set_int(s, "dst_format", out->format, 0);
    av_opt_set_int(s, "sws_flags", flags | SWS_ACCURATE_RND | SWS_BITEXACT | SWS_FULL_CHR_H_INT | SWS_FULL_CHR_H_INP, 0);
    av_opt_set_int(s, "threads", threads, 0);
    if (sws_init_context(s, NULL, NULL) < 0) return 1;
    const int *table = sws_getCoefficients(SWS_CS_ITU709);
    sws_setColorspaceDetails(s, table, full_range(in), table, full_range(out), 0, 1 << 16, 1 << 16);
    for (int i = 0; i < runs; i++) {
        uint64_t start = nanos();
        if (sws_scale_frame(s, out, in) < 0) return 1;
        printf("%" PRIu64 "\n", nanos() - start);
    }
    if (argc == 12) {
        FILE *f = fopen(argv[11], "wb");
        if (!f || av_image_copy_to_buffer(result, out_size, (const uint8_t *const *)out->data, out->linesize,
                                          out->format, out->width, out->height, 1) < 0 ||
            fwrite(result, 1, (size_t)out_size, f) != (size_t)out_size || fclose(f)) return 1;
    }
    sws_freeContext(s);
    av_frame_free(&in);
    av_frame_free(&out);
    free(bytes);
    free(result);
    return 0;
}
