#include <mpg123.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t nanos(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    FILE *f = fopen(argv[1], "rb");
    if (!f || fseek(f, 0, SEEK_END)) return 1;
    long size = ftell(f);
    if (size <= 0 || fseek(f, 0, SEEK_SET)) return 1;
    unsigned char *data = malloc((size_t)size);
    if (!data || fread(data, 1, size, f) != (size_t)size) return 1;
    fclose(f);
    mpg123_handle *decoder = mpg123_new(NULL, NULL);
    if (!decoder) return 1;
    mpg123_param(decoder, MPG123_REMOVE_FLAGS, MPG123_GAPLESS, 0);
    mpg123_param(decoder, MPG123_ADD_FLAGS, MPG123_IGNORE_INFOFRAME | MPG123_QUIET, 0);
    mpg123_format_none(decoder);
    const long *rates;
    size_t count;
    mpg123_rates(&rates, &count);
    for (size_t i = 0; i < count; ++i)
        mpg123_format(decoder, rates[i], MPG123_MONO | MPG123_STEREO, MPG123_ENC_FLOAT_32);
    if (mpg123_open_feed(decoder) != MPG123_OK ||
        mpg123_feed(decoder, data, size) != MPG123_OK) return 1;
    int channels = 0;
    for (;;) {
        unsigned char *output;
        size_t bytes;
        uint64_t start = nanos();
        int status = mpg123_decode_frame(decoder, NULL, &output, &bytes);
        uint64_t elapsed = nanos() - start;
        if (status == MPG123_NEW_FORMAT) {
            long rate;
            int encoding;
            if (mpg123_getformat(decoder, &rate, &channels, &encoding) != MPG123_OK ||
                encoding != MPG123_ENC_FLOAT_32) return 1;
        } else if (status == MPG123_NEED_MORE || status == MPG123_DONE) break;
        else if (status != MPG123_OK) return 1;
        if (bytes) printf("%zu %llu\n", bytes / (channels * sizeof(float)), (unsigned long long)elapsed);
    }
    mpg123_delete(decoder);
    free(data);
    return 0;
}
