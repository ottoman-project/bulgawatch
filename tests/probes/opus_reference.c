#include <opus/opus.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint32_t be32(const uint8_t *p) {
    return (uint32_t)p[0] << 24 | (uint32_t)p[1] << 16 | (uint32_t)p[2] << 8 | p[3];
}

static uint64_t now_ns(void) {
    struct timespec value;
    clock_gettime(CLOCK_MONOTONIC, &value);
    return (uint64_t)value.tv_sec * 1000000000 + value.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 4 || (strcmp(argv[1], "--pcm") && strcmp(argv[1], "--benchmark")) ||
        (strcmp(argv[2], "1") && strcmp(argv[2], "2"))) {
        fprintf(stderr, "usage: opus_reference --pcm|--benchmark 1|2 packets.bit\n");
        return 2;
    }
    if (strcmp(opus_get_version_string(), "libopus 1.6.1")) {
        fprintf(stderr, "expected libopus 1.6.1, found %s\n", opus_get_version_string());
        return 2;
    }
    int benchmark = !strcmp(argv[1], "--benchmark");
    int channels = atoi(argv[2]);
    int error;
    OpusDecoder *decoder = opus_decoder_create(48000, channels, &error);
    FILE *file = fopen(argv[3], "rb");
    if (!decoder || !file || fseek(file, 0, SEEK_END)) return 1;
    long size = ftell(file);
    if (size <= 0 || fseek(file, 0, SEEK_SET)) return 1;
    uint8_t *bytes = malloc((size_t)size);
    if (!bytes || fread(bytes, 1, (size_t)size, file) != (size_t)size) return 1;
    fclose(file);
    float pcm[5760 * 2];
    size_t pos = 0;
    while (pos < (size_t)size) {
        if ((size_t)size - pos < 8) return 1;
        uint32_t length = be32(bytes + pos);
        uint32_t expected = be32(bytes + pos + 4);
        pos += 8;
        if (!length || length > INT32_MAX || length > (size_t)size - pos) return 1;
        uint64_t start = now_ns();
        int samples = opus_decode_float(decoder, bytes + pos, (int)length, pcm, 5760, 0);
        uint64_t elapsed = now_ns() - start;
        opus_uint32 range;
        if (samples < 0 || opus_decoder_ctl(decoder, OPUS_GET_FINAL_RANGE(&range)) || range != expected) {
            fprintf(stderr, "invalid samples or range at byte %zu\n", pos);
            return 1;
        }
        if (benchmark) printf("%d %u %llu\n", samples, range, (unsigned long long)elapsed);
        else if (fwrite(pcm, sizeof(float) * channels, samples, stdout) != (size_t)samples) return 1;
        pos += length;
    }
    free(bytes);
    opus_decoder_destroy(decoder);
    return fflush(stdout) != 0;
}
