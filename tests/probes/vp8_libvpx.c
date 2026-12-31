#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vpx/vp8dx.h>
#include <vpx/vpx_decoder.h>

static uint64_t little(const unsigned char *p, int n) {
    uint64_t v = 0;
    while (n) v = (v << 8) | p[--n];
    return v;
}
static uint64_t nanos(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) exit(1);
    return (uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec;
}
static int time_frame(vpx_codec_ctx_t *ctx, const unsigned char *data, unsigned size, uint64_t pts) {
    uint64_t start = nanos();
    if (vpx_codec_decode(ctx, data, size, NULL, 0)) return 1;
    vpx_codec_iter_t iter = NULL;
    int shown = vpx_codec_get_frame(ctx, &iter) != NULL;
    printf("%" PRIu64 " %s %" PRIu64 "\n", pts, shown ? "true" : "false", nanos() - start);
    return 0;
}
static int time_packet(vpx_codec_ctx_t *ctx, const unsigned char *data, size_t size, uint64_t pts, int vp9) {
    unsigned marker = data[size-1], width = 1+((marker >> 3)&3), count = 1+(marker&7);
    size_t index = 2+width*count;
    if (!vp9 || (marker >> 5) != 6 || size < index || data[size-index] != marker)
        return time_frame(ctx, data, (unsigned)size, pts);
    size_t end = size-index, pos = 0;
    for (unsigned i = 0; i < count; i++) {
        unsigned n = (unsigned)little(data+end+1+width*i, width);
        if (!n || n > end-pos || time_frame(ctx, data+pos, n, pts)) return 1;
        pos += n;
    }
    return pos != end;
}
int main(int argc, char **argv) {
    int row_mt = argc == 4 && !strcmp(argv[3], "--row-mt");
    if ((argc != 3 && !row_mt) || (strcmp(argv[1], "1") && strcmp(argv[1], "2") && strcmp(argv[1], "4"))) return 2;
    FILE *input = fopen(argv[2], "rb");
    unsigned char header[32];
    if (!input || fread(header, 1, 32, input) != 32 || memcmp(header, "DKIF", 4) ||
        (memcmp(header + 8, "VP80", 4) && memcmp(header + 8, "VP90", 4)) || little(header + 6, 2) < 32 ||
        fseek(input, (long)little(header + 6, 2), SEEK_SET)) return 1;
    int vp9 = !memcmp(header + 8, "VP90", 4);
    if (row_mt && !vp9) return 2;
    vpx_codec_ctx_t ctx;
    vpx_codec_dec_cfg_t cfg = {.threads = (unsigned)atoi(argv[1])};
    if (vpx_codec_dec_init(&ctx, vp9 ? vpx_codec_vp9_dx() : vpx_codec_vp8_dx(), &cfg, 0)) return 1;
    if (row_mt) {
#ifdef VPX_CTRL_VP9_DECODE_SET_ROW_MT
        if (vpx_codec_control(&ctx, VP9D_SET_ROW_MT, 1)) return 1;
#else
        fputs("This libvpx build lacks the VP9 row-multithreading control.\n", stderr);
        return 2;
#endif
    }
    unsigned char *packet = NULL;
    size_t capacity = 0;
    int error = 0;
    for (;;) {
        size_t got = fread(header, 1, 12, input);
        if (!got && feof(input)) break;
        size_t size = little(header, 4);
        if (got != 12 || !size || size > 67108864) { error = 1; break; }
        if (size > capacity) {
            unsigned char *grown = realloc(packet, size);
            if (!grown) { error = 1; break; }
            packet = grown;
            capacity = size;
        }
        if (fread(packet, 1, size, input) != size) { error = 1; break; }
        if (time_packet(&ctx, packet, size, little(header + 4, 8), vp9)) { error = 1; break; }
    }
    vpx_codec_destroy(&ctx);
    free(packet);
    fclose(input);
    return error;
}
