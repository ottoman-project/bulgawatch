#include <vorbis/codec.h>
#include <vorbis/vorbisenc.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t nanos(void) {
    struct timespec time;
    clock_gettime(CLOCK_MONOTONIC, &time);
    return (uint64_t)time.tv_sec * 1000000000 + time.tv_nsec;
}

static int decode(const char *path, int benchmark) {
    FILE *file = fopen(path, "rb");
    if (!file || fseek(file, 0, SEEK_END)) return 1;
    long size = ftell(file);
    if (size <= 0 || fseek(file, 0, SEEK_SET)) return 1;
    unsigned char *bytes = malloc(size);
    if (!bytes || fread(bytes, 1, size, file) != (size_t)size) return 1;
    fclose(file);
    vorbis_info info;
    vorbis_comment comment;
    vorbis_dsp_state state;
    vorbis_block block;
    vorbis_info_init(&info);
    vorbis_comment_init(&comment);
    float interleaved[8192];
    long at = 0;
    int index = 0;
    while (at < size) {
        if (size - at < 4) return 1;
        uint32_t n = (uint32_t)bytes[at] << 24 | (uint32_t)bytes[at+1] << 16 |
                     (uint32_t)bytes[at+2] << 8 | bytes[at+3];
        at += 4;
        if (n > size - at) return 1;
        ogg_packet packet = {.packet = bytes + at, .bytes = n, .b_o_s = index == 0,
                             .granulepos = -1, .packetno = index};
        at += n;
        if (index < 3) {
            if (vorbis_synthesis_headerin(&info, &comment, &packet)) return 1;
            if (index == 2 && (info.channels > 2 || vorbis_synthesis_init(&state, &info) ||
                               vorbis_block_init(&state, &block))) return 1;
        } else {
            uint64_t start = nanos();
            if (vorbis_synthesis(&block, &packet) || vorbis_synthesis_blockin(&state, &block)) return 1;
            float **pcm;
            int samples = vorbis_synthesis_pcmout(&state, &pcm);
            if (samples < 0 || samples * info.channels > 8192) return 1;
            for (int i = 0; i < samples; ++i)
                for (int c = 0; c < info.channels; ++c)
                    interleaved[i * info.channels + c] = pcm[c][i];
            if (vorbis_synthesis_read(&state, samples)) return 1;
            __asm__ volatile("" : : "m"(interleaved) : "memory");
            uint64_t elapsed = nanos() - start;
            if (benchmark) printf("%d %llu\n", samples, (unsigned long long)elapsed);
            else if (fwrite(interleaved, sizeof(float)*info.channels, samples, stdout) != (size_t)samples) return 1;
        }
        index++;
    }
    if (index < 3) return 1;
    vorbis_block_clear(&block);
    vorbis_dsp_clear(&state);
    vorbis_comment_clear(&comment);
    vorbis_info_clear(&info);
    free(bytes);
    return fflush(stdout) != 0;
}

static int fixture(int channels, int rate, const char *signal) {
    vorbis_info info;
    vorbis_comment comment;
    vorbis_dsp_state state;
    vorbis_block block;
    ogg_stream_state stream;
    ogg_page page;
    ogg_packet id, tags, setup, packet;
    vorbis_info_init(&info);
    vorbis_comment_init(&comment);
    if (channels < 1 || channels > 8 || rate < 8000 || rate > 96000 ||
        vorbis_encode_init_vbr(&info, channels, rate, .5f) ||
        vorbis_analysis_init(&state, &info) || vorbis_block_init(&state, &block) ||
        ogg_stream_init(&stream, 17) || vorbis_analysis_headerout(&state, &comment, &id, &tags, &setup)) return 1;
    ogg_stream_packetin(&stream, &id);
    ogg_stream_packetin(&stream, &tags);
    ogg_stream_packetin(&stream, &setup);
    while (ogg_stream_flush(&stream, &page)) {
        fwrite(page.header, 1, page.header_len, stdout);
        fwrite(page.body, 1, page.body_len, stdout);
    }
    int total = rate * 3;
    uint32_t noise = 123;
    for (int at = 0; at <= total;) {
        int n = total-at > 256 ? 256 : total-at;
        if (n) {
            float **data = vorbis_analysis_buffer(&state, n);
            for (int i = 0; i < n; ++i) {
                noise = noise * 1664525u + 1013904223u;
                for (int c = 0; c < channels; ++c) {
                    double t = (double)(at+i)/rate;
                    double tone = .36*sin(6.283185307179586*(311+192*c)*t);
                    if (!strcmp(signal, "transitions") && (at+i) % (rate/7) < rate/200)
                        tone += .4*((double)noise/2147483648.0-1.0);
                    data[c][i] = !strcmp(signal, "silence") ? 0 : tone;
                }
            }
        }
        vorbis_analysis_wrote(&state, n);
        while (vorbis_analysis_blockout(&state, &block) == 1) {
            vorbis_analysis(&block, NULL);
            vorbis_bitrate_addblock(&block);
            while (vorbis_bitrate_flushpacket(&state, &packet)) {
                ogg_stream_packetin(&stream, &packet);
                while (ogg_stream_pageout(&stream, &page)) {
                    fwrite(page.header, 1, page.header_len, stdout);
                    fwrite(page.body, 1, page.body_len, stdout);
                }
            }
        }
        if (!n) break;
        at += n;
    }
    ogg_stream_clear(&stream);
    vorbis_block_clear(&block);
    vorbis_dsp_clear(&state);
    vorbis_comment_clear(&comment);
    vorbis_info_clear(&info);
    return ferror(stdout) || fflush(stdout);
}
int main(int argc, char **argv) {
    if (!strstr(vorbis_version_string(), "1.3.7")) {
        fprintf(stderr, "expected libvorbis 1.3.7, found %s\n", vorbis_version_string());
        return 2;
    }
    if (argc == 5 && !strcmp(argv[1], "--fixture"))
        return fixture(atoi(argv[2]), atoi(argv[3]), argv[4]);
    if (argc != 3 || (strcmp(argv[1], "--pcm") && strcmp(argv[1], "--benchmark"))) return 2;
    return decode(argv[2], !strcmp(argv[1], "--benchmark"));
}
