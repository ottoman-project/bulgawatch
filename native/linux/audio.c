#include "audio.h"
#include "audio_ring.h"
#include <alsa/asoundlib.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { STEREO = 0x3, MAX_CHANNELS = 8 };
struct BWAudio {
    snd_pcm_t *pcm; BWAudioRing ring; pthread_t thread;
    double rate, last_position; snd_pcm_uframes_t period, buffer;
    int started; _Atomic int stop, error;
    int map[MAX_CHANNELS], mapped;
    uint32_t wanted, layout;
};
static _Thread_local char error_text[512];
const char *bw_audio_error(void) { return error_text; }
static int fail(const char *operation, int code) { snprintf(error_text, sizeof error_text, "%s failed (%s)", operation, snd_strerror(code)); return BW_FAILED; }
static uint64_t now_ns(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec; }

static uint32_t speaker(unsigned position, int sides_only) {
    switch (position) {
    case SND_CHMAP_FL: return 0x1; case SND_CHMAP_FR: return 0x2; case SND_CHMAP_FC: return 0x4; case SND_CHMAP_LFE: return 0x8;
    case SND_CHMAP_RL: return sides_only ? 0x200 : 0x10; case SND_CHMAP_RR: return sides_only ? 0x400 : 0x20;
    case SND_CHMAP_SL: return 0x200; case SND_CHMAP_SR: return 0x400; case SND_CHMAP_RC: return 0x100;
    case SND_CHMAP_FLC: return 0x40; case SND_CHMAP_FRC: return 0x80; default: return 0;
    }
}
static void choose_map(BWAudio *a, unsigned channels) {
    static const unsigned usual[MAX_CHANNELS] = {SND_CHMAP_FL, SND_CHMAP_FR, SND_CHMAP_RL, SND_CHMAP_RR, SND_CHMAP_FC, SND_CHMAP_LFE, SND_CHMAP_SL, SND_CHMAP_SR};
    snd_pcm_chmap_t *map = snd_pcm_get_chmap(a->pcm);
    int sides_only = (a->layout & 0x600) && !(a->layout & 0x30), known = map && map->channels == channels;
    a->mapped = 0;
    for (unsigned i = 0; i < channels; ++i) {
        uint32_t bit = speaker(known ? map->pos[i] & 0xffff : usual[i], sides_only);
        if (channels <= 2 && !(bit & a->layout)) bit = 1u << i;
        a->map[i] = bit & a->layout ? __builtin_popcount(a->layout & (bit - 1)) : -1;
        if (a->map[i] != (int)i) a->mapped = 1;
    }
    free(map);
}
static void *play(void *context) {
    BWAudio *a = context; const uint32_t channels = a->ring.channels; snd_pcm_uframes_t frames = a->period;
    float *samples = malloc(frames * channels * sizeof *samples), *ordered = malloc(frames * channels * sizeof *samples);
    if (!samples || !ordered) atomic_store(&a->error, -ENOMEM);
    while (samples && ordered && !atomic_load(&a->stop)) {
        uint32_t copied = bw_ring_render(&a->ring, samples, (uint32_t)frames); const float *from = samples;
        if (a->mapped) {
            for (size_t i = 0; i < frames; ++i) for (uint32_t c = 0; c < channels; ++c)
                ordered[i * channels + c] = a->map[c] < 0 ? 0 : samples[i * channels + (uint32_t)a->map[c]];
            from = ordered;
        }
        for (snd_pcm_uframes_t done = 0; done < frames && !atomic_load(&a->stop);) {
            snd_pcm_sframes_t n = snd_pcm_writei(a->pcm, from + done * channels, frames - done);
            if (n == -EAGAIN) { snd_pcm_wait(a->pcm, 20); continue; }
            if (n < 0) n = snd_pcm_recover(a->pcm, (int)n, 1);
            if (n < 0) { atomic_store(&a->error, (int)n); goto finished; }
            done += (snd_pcm_uframes_t)n;
        }
        snd_pcm_sframes_t delay = 0;
        if (copied && !snd_pcm_delay(a->pcm, &delay)) {
            double left = (double)delay - (double)(frames - copied);
            bw_ring_clock_publish(&a->ring, now_ns() + (uint64_t)(fmax(0, left) / a->rate * 1e9));
        }
    }
finished:
    free(samples); free(ordered);
    return NULL;
}
static int open_with(BWAudio *a, uint32_t layout) {
    unsigned channels = (unsigned)__builtin_popcount(layout), rate = 48000; snd_pcm_hw_params_t *hardware; int direction = 0;
    snd_pcm_uframes_t period = 480, buffer = 1920; int result = snd_pcm_open(&a->pcm, "default", SND_PCM_STREAM_PLAYBACK, 0);
    if (result < 0) { a->pcm = NULL; return fail("Opening the sound device", result); }
    snd_pcm_hw_params_alloca(&hardware);
    if ((result = snd_pcm_hw_params_any(a->pcm, hardware)) < 0 || (result = snd_pcm_hw_params_set_access(a->pcm, hardware, SND_PCM_ACCESS_RW_INTERLEAVED)) < 0 ||
        (result = snd_pcm_hw_params_set_format(a->pcm, hardware, SND_PCM_FORMAT_FLOAT)) < 0 || (result = snd_pcm_hw_params_set_channels(a->pcm, hardware, channels)) < 0 ||
        (result = snd_pcm_hw_params_set_rate_near(a->pcm, hardware, &rate, &direction)) < 0 ||
        (result = snd_pcm_hw_params_set_period_size_near(a->pcm, hardware, &period, &direction)) < 0 ||
        (result = snd_pcm_hw_params_set_buffer_size_near(a->pcm, hardware, &buffer)) < 0 || (result = snd_pcm_hw_params(a->pcm, hardware)) < 0) {
        snd_pcm_close(a->pcm); a->pcm = NULL;
        return fail("Setting the sound format", result);
    }
    a->rate = rate; a->period = period; a->buffer = buffer; a->layout = layout;
    choose_map(a, channels);
    if (bw_ring_init(&a->ring, rate * 2, channels)) { snd_pcm_close(a->pcm); a->pcm = NULL; return fail("Audio ring allocation", -ENOMEM); }
    return 0;
}
static int32_t configure(BWAudio *a) {
    uint32_t wanted = a->wanted ? a->wanted : STEREO;
    atomic_store(&a->error, 0);
    if (__builtin_popcount(wanted) <= MAX_CHANNELS && !open_with(a, wanted)) return 0;
    return wanted == STEREO ? BW_FAILED : open_with(a, STEREO);
}
int32_t bw_audio_stop(BWAudio *a) {
    if (!a->started) return 0;
    atomic_store(&a->stop, 1);
    pthread_join(a->thread, NULL);
    snd_pcm_drop(a->pcm);
    a->started = 0;
    return 0;
}
static void shut(BWAudio *a) {
    bw_audio_stop(a);
    if (a->pcm) { snd_pcm_close(a->pcm); bw_ring_destroy(&a->ring); }
    a->pcm = NULL; a->last_position = 0;
}
BWAudio *bw_audio_open(uint32_t layout) {
    BWAudio *a = calloc(1, sizeof *a);
    if (!a) { fail("Audio allocation", -ENOMEM); return NULL; }
    a->wanted = layout;
    if (configure(a)) { free(a); return NULL; }
    return a;
}
int32_t bw_audio_reopen(BWAudio *a) {
    uint64_t frames = atomic_load(&a->ring.underrun_total_frames), callbacks = atomic_load(&a->ring.underrun_callbacks); uint32_t gain = atomic_load(&a->ring.gain_bits);
    shut(a);
    if (configure(a)) return BW_FAILED;
    atomic_store(&a->ring.underrun_total_frames, frames); atomic_store(&a->ring.underrun_callbacks, callbacks); atomic_store(&a->ring.gain_bits, gain);
    return 0;
}
void bw_audio_close(BWAudio *a) { if (a) { shut(a); free(a); } }
int32_t bw_audio_start(BWAudio *a) {
    if (a->started) return 0;
    int result = snd_pcm_prepare(a->pcm);
    if (result < 0) return fail("Starting the sound device", result);
    atomic_store(&a->stop, 0);
    result = pthread_create(&a->thread, NULL, play, a);
    if (result) return fail("Starting the sound thread", -result);
    a->started = 1;
    return 0;
}
int32_t bw_audio_reset(BWAudio *a) {
    bw_audio_stop(a);
    bw_ring_reset(&a->ring);
    a->last_position = 0; atomic_store(&a->error, 0);
    return 0;
}
void bw_audio_pause(BWAudio *a, int32_t paused) { atomic_store_explicit(&a->ring.paused, paused != 0, memory_order_release); }
void bw_audio_finish(BWAudio *a) { bw_ring_finish(&a->ring); }
void bw_audio_volume(BWAudio *a, float volume) { bw_ring_gain(&a->ring, volume); }
uint32_t bw_audio_write(BWAudio *a, const float *samples, uint32_t frames) { return bw_ring_write(&a->ring, samples, frames); }
BWAudioStatus bw_audio_status(BWAudio *a) {
    uint64_t time = now_ns(); double position = bw_ring_position(&a->ring, time, a->rate) / a->rate;
    // An underrun can change the mapping; never go back.
    if (position < a->last_position) position = a->last_position;
    a->last_position = position;
    return (BWAudioStatus){position, (double)bw_ring_queued(&a->ring) / a->rate, (double)time / 1e9, (double)a->buffer / a->rate,
        atomic_load(&a->ring.underrun_frames), atomic_load(&a->ring.underrun_total_frames), atomic_load(&a->ring.underrun_callbacks),
        (int32_t)a->rate, a->started, atomic_load(&a->error), a->layout, 0};
}
