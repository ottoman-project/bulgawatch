#include <libavcodec/avcodec.h>
#include <libavformat/avformat.h>
#include <stdio.h>
#include <time.h>

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}
int main(int argc, char **argv) {
    AVFormatContext *in = NULL;
    const AVCodec *codec = NULL;
    if (argc < 2 || argc > 3 || avformat_open_input(&in, argv[1], NULL, NULL) < 0 || avformat_find_stream_info(in, NULL) < 0)
        return 1;
    int stream = av_find_best_stream(in, AVMEDIA_TYPE_AUDIO, -1, -1, &codec, 0);
    if (stream < 0)
        return 1;
    if (argc == 3)
        codec = avcodec_find_decoder_by_name(argv[2]);
    AVCodecContext *c = avcodec_alloc_context3(codec);
    AVPacket *p = av_packet_alloc();
    AVFrame *f = av_frame_alloc();
    if (!c || !p || !f || avcodec_parameters_to_context(c, in->streams[stream]->codecpar) < 0)
        return 1;
    c->thread_count = 1;
    if (avcodec_open2(c, codec, NULL) < 0)
        return 1;
    long long total = 0;
    int ended = 0;
    double start = now();
    while (!ended) {
        ended = av_read_frame(in, p) < 0;
        if (!ended && p->stream_index != stream) {
            av_packet_unref(p);
            continue;
        }
        avcodec_send_packet(c, ended ? NULL : p);
        while (avcodec_receive_frame(c, f) >= 0)
            total += f->nb_samples;
        av_packet_unref(p);
    }
    printf("%lld %d %d %f\n", total, c->ch_layout.nb_channels, c->sample_rate, now() - start);
    return 0;
}
