#include "audio.h"
#include "audio_ring.h"
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
struct BWAudio { BWAudioRing ring; uint64_t tick, started_at, inflight_ns; int started, starve, rate, moving; uint32_t layout, next_layout; double move_at; double last_position, held_advance; FILE *capture, *track_trace; int track_logged; };
static uint64_t now_ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return (uint64_t)t.tv_sec * 1000000000 + t.tv_nsec;
}
const char *bw_audio_error(void) { return "fake audio failure"; }

BWAudio *bw_audio_open(uint32_t layout) {
    BWAudio *a = calloc(1, sizeof *a);
    if (!a) return NULL;
    const char *device = getenv("BULGAWATCH_TEST_AUDIO_LAYOUT"), *move = getenv("BULGAWATCH_TEST_AUDIO_MOVE");
    a->layout = layout ? layout : device ? (uint32_t)strtoul(device, NULL, 0) : 3;
    if (move) { char *end; a->move_at = strtod(move, &end); a->next_layout = (uint32_t)strtoul(end + 1, NULL, 0); a->moving = 1; }
    if (bw_ring_init(&a->ring, 96000, (uint32_t)__builtin_popcount(a->layout))) { free(a); return NULL; }
    if (a && getenv("BULGAWATCH_TEST_PCM")) {
        a->capture = fopen(getenv("BULGAWATCH_TEST_PCM"), "wb");
        if (!a->capture) { bw_ring_destroy(&a->ring); free(a); return NULL; }
    }
    if (a && getenv("BULGAWATCH_TEST_TRACK_TRACE")) {
        a->track_trace=fopen(getenv("BULGAWATCH_TEST_TRACK_TRACE"),"w");
        if (!a->track_trace) abort();
    }
    if (a) a->rate = getenv("BULGAWATCH_TEST_AUDIO_RATE") && !strcmp(getenv("BULGAWATCH_TEST_AUDIO_RATE"), "44100") ? 44100 : 48000;
    if (a) a->starve = getenv("BULGAWATCH_TEST_AUDIO_STARVE") != NULL;
    if (a && getenv("BULGAWATCH_TEST_AUDIO_LATENCY")) a->inflight_ns = 100000000;
    return a;
}
int32_t bw_audio_reopen(BWAudio *a) {
    uint64_t frames = atomic_load(&a->ring.underrun_total_frames), callbacks = atomic_load(&a->ring.underrun_callbacks);
    if (a->capture) printf("audio-reopen offset=%ld from=0x%x to=0x%x\n", ftell(a->capture), a->layout, a->next_layout);
    bw_ring_destroy(&a->ring);
    a->layout = a->next_layout; a->moving = 0; a->started = 0; a->last_position = 0;
    if (bw_ring_init(&a->ring, 96000, (uint32_t)__builtin_popcount(a->layout))) return BW_FAILED;
    atomic_store(&a->ring.underrun_total_frames, frames); atomic_store(&a->ring.underrun_callbacks, callbacks);
    return 0;
}
void bw_audio_close(BWAudio *a) {
    if (a) {
        if (a->inflight_ns) printf("audio-inflight held_advance_s=%.6f\n", a->held_advance);
        if (a->track_trace) fclose(a->track_trace);
        if (a->capture) fclose(a->capture);
        bw_ring_destroy(&a->ring); free(a);
    }
}
int32_t bw_audio_start(BWAudio *a) { a->started = 1; a->tick = now_ns(); a->started_at = a->tick; return 0; }
int32_t bw_audio_stop(BWAudio *a) { (void)bw_audio_status(a); a->started = 0; return 0; }
int32_t bw_audio_reset(BWAudio *a) {
    a->started = 0; bw_ring_reset(&a->ring);
    a->last_position = 0; a->track_logged=0;
    if (getenv("BULGAWATCH_TEST_RETIME")) {
        struct timespec delay = {0, 80000000}; nanosleep(&delay, NULL);
    }
    return 0;
}
void bw_audio_pause(BWAudio *a, int32_t paused) { atomic_store(&a->ring.paused, paused != 0); }
void bw_audio_finish(BWAudio *a) { bw_ring_finish(&a->ring); }
void bw_audio_volume(BWAudio *a, float volume) { bw_ring_gain(&a->ring, volume); }
uint32_t bw_audio_write(BWAudio *a, const float *samples, uint32_t frames) {
    if (a->starve && a->started && now_ns() - a->started_at < 400000000) return 0;
    uint32_t count = bw_ring_write(&a->ring, samples, frames);
    if (a->capture) {
        if (a->track_trace && count && !a->track_logged) {
            uint32_t bits=atomic_load(&a->ring.gain_bits); float gain; memcpy(&gain,&bits,sizeof gain);
            fprintf(a->track_trace,"offset=%ld gain=%.6f paused=%d\n",ftell(a->capture),gain,atomic_load(&a->ring.paused));
            a->track_logged=1;
        }
        if (samples) { if (fwrite(samples, sizeof(float) * a->ring.channels, count, a->capture) != count) abort(); }
        else {
            const float zero[256 * 8] = {0}; uint32_t left = count;
            while (left) { uint32_t n = left > 256 ? 256 : left;
                if (fwrite(zero, sizeof(float) * a->ring.channels, n, a->capture) != n) abort(); left -= n; }
        }
    }
    return count;
}
BWAudioStatus bw_audio_status(BWAudio *a) {
    uint64_t now = now_ns();
    float scratch[480 * 8];
    while (a->started && now - a->tick >= 10000000) {
        a->tick += 10000000;
        if (bw_ring_render(&a->ring, scratch, (uint32_t)a->rate / 100)) bw_ring_clock_publish(&a->ring, a->tick + a->inflight_ns);
    }
    double position = bw_ring_position(&a->ring, now, a->rate) / a->rate;
    if (position < a->last_position) position = a->last_position;
    if (a->started && atomic_load(&a->ring.paused)) a->held_advance += position - a->last_position;
    a->last_position = position;
    BWAudioStatus s = {position,
        (double)bw_ring_queued(&a->ring) / a->rate, (double)now / 1e9, 0,
        atomic_load(&a->ring.underrun_frames),
        atomic_load(&a->ring.underrun_total_frames), atomic_load(&a->ring.underrun_callbacks), a->rate, a->started, 0,
        a->layout, a->moving && position >= a->move_at};
    return s;
}
