#include <libavcodec/avcodec.h>
#include <dlfcn.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int (*receive_frame)(AVCodecContext *, AVFrame *);
static pthread_once_t once = PTHREAD_ONCE_INIT;
static _Thread_local unsigned frames;
static _Atomic unsigned delayed;
extern _Atomic int bw_test_recoveries;
static void resolve(void) {
    receive_frame = dlsym(RTLD_NEXT, "avcodec_receive_frame");
    if (!receive_frame) abort();
}
int avcodec_receive_frame(AVCodecContext *context, AVFrame *frame) {
    pthread_once(&once, resolve);
    int result = receive_frame(context, frame);
    if (result || context->codec_type != AVMEDIA_TYPE_VIDEO) return result;
    ++frames;
    const char *mode = getenv("BULGAWATCH_TEST_DECODE_SLOW");
    // A pause of the display makes the player wait before it blames the decoder. On a busy computer
    // a fixed number of slow frames could pass in that time, so go on until it has recovered once.
    const int waiting = !atomic_load(&bw_test_recoveries);
    long ms = 0;
    if (mode && !strcmp(mode, "burst") && frames >= 16 && (frames < 42 || waiting)) ms = 80;
    if (mode && !strcmp(mode, "steady") && frames >= 16) ms = 65;
    if (mode && !strcmp(mode, "start")) ms = frames == 1 ? 700 : 65;
    if (mode && !strcmp(mode, "late") && frames == 1) ms = 1500;
    if (mode && !strcmp(mode, "stall") && (frames == 18 || (waiting && frames > 18 && frames % 24 == 18))) ms = 1600;
    if (ms) {
        atomic_fetch_add(&delayed, 1);
        struct timespec delay = {ms / 1000, (ms % 1000) * 1000000};
        while (nanosleep(&delay, &delay) != 0) {}
    }
    return result;
}
__attribute__((destructor)) static void report(void) {
    fprintf(stderr, "[decode-slow] delayed=%u\n", atomic_load(&delayed));
}
