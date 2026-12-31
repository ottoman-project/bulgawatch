#include <libavcodec/avcodec.h>
#include <libavutil/intreadwrite.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static int64_t ticks(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *in = fopen(argv[2], "rb");
    if (!in) return 1;
    const AVCodec *codec = avcodec_find_decoder(AV_CODEC_ID_MPEG2VIDEO);
    AVCodecContext *ctx = avcodec_alloc_context3(codec);
    AVFrame *frame = av_frame_alloc();
    if (!codec || !ctx || !frame) return 1;
    ctx->thread_count = atoi(argv[1]);
    ctx->thread_type = FF_THREAD_SLICE;
    if (avcodec_open2(ctx, codec, NULL) < 0) return 1;

    AVPacket *packets[4096] = {0};
    int count = 0;
    uint8_t header[4];
    while (fread(header, 1, 4, in) == 4) {
        uint32_t size = AV_RB32(header);
        if (count == 4096 || !size || size > (1U << 26)) return 1;
        AVPacket *packet = av_packet_alloc();
        if (!packet || av_new_packet(packet, (int)size) < 0 ||
            fread(packet->data, 1, size, in) != size) return 1;
        packets[count++] = packet;
    }
    fclose(in);
    int frames = 0;
    for (int i = 0; i <= count; ++i) {
        int64_t start = ticks();
        if (avcodec_send_packet(ctx, i == count ? NULL : packets[i]) < 0) return 1;
        int result;
        while ((result = avcodec_receive_frame(ctx, frame)) == 0) {
            ++frames;
            av_frame_unref(frame);
        }
        int64_t elapsed = ticks() - start;
        if (result != AVERROR(EAGAIN) && result != AVERROR_EOF) return 1;
        printf("%lld\n", (long long)elapsed);
    }
    for (int i = 0; i < count; ++i) av_packet_free(&packets[i]);
    av_frame_free(&frame);
    avcodec_free_context(&ctx);
    return count && frames == count ? 0 : 1;
}
