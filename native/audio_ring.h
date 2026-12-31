#ifndef BULGAWATCH_AUDIO_RING_H
#define BULGAWATCH_AUDIO_RING_H
#include <stdatomic.h>
#include <stdint.h>
#include "status.h"
#include <stddef.h>
// Single producer, single consumer. Reset/destruction require a stopped consumer.
typedef struct BWAudioRing {
    float *samples;
    uint32_t capacity, channels;
    _Atomic uint64_t written, read, underrun_frames;
    // Lifetime counters survive seeks; finished suppresses expected EOF silence.
    _Atomic uint64_t underrun_total_frames, underrun_callbacks;
    _Atomic uint32_t finished;
    _Atomic uint32_t paused, gain_bits;
    _Atomic uint64_t clock_sequence, clock_frames, clock_end_ns;
} BWAudioRing;
int bw_ring_init(BWAudioRing *ring, uint32_t capacity, uint32_t channels);
void bw_ring_destroy(BWAudioRing *ring);
void bw_ring_reset(BWAudioRing *ring);
void bw_ring_finish(BWAudioRing *ring);
uint32_t bw_ring_write(BWAudioRing *ring, const float *samples, uint32_t frames);
uint32_t bw_ring_render(BWAudioRing *ring, float *output, uint32_t frames);
void bw_ring_gain(BWAudioRing *ring, float gain);
uint64_t bw_ring_queued(const BWAudioRing *ring);
void bw_ring_clock_publish(BWAudioRing *ring, uint64_t end_ns);
double bw_ring_position(const BWAudioRing *ring, uint64_t now_ns, double sample_rate);
#endif
