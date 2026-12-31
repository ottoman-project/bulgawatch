#include "audio_ring.h"
#include <stdlib.h>
#include <string.h>
#include <math.h>
_Static_assert(ATOMIC_LLONG_LOCK_FREE == 2 && ATOMIC_INT_LOCK_FREE == 2,
               "Audio callback requires lock-free integer atomics");
int bw_ring_init(BWAudioRing *r, uint32_t capacity, uint32_t channels) {
    if (!capacity || capacity > 768000 || !channels || channels > 8) return BW_FAILED;
    memset(r, 0, sizeof *r);
    r->samples = calloc((size_t)capacity * channels, sizeof(float));
    if (!r->samples) return BW_FAILED;
    r->capacity = capacity; r->channels = channels;
    atomic_init(&r->written, 0); atomic_init(&r->read, 0);
    atomic_init(&r->underrun_frames, 0); atomic_init(&r->paused, 0);
    atomic_init(&r->gain_bits, 0); atomic_init(&r->clock_sequence, 0);
    atomic_init(&r->clock_frames, 0); atomic_init(&r->clock_end_ns, 0);
    atomic_init(&r->underrun_total_frames, 0); atomic_init(&r->underrun_callbacks, 0);
    atomic_init(&r->finished, 0);
    bw_ring_gain(r, 1.0f);
    return 0;
}
void bw_ring_destroy(BWAudioRing *r) { free(r->samples); r->samples = NULL; }
void bw_ring_reset(BWAudioRing *r) {
    atomic_store(&r->written, 0); atomic_store(&r->read, 0);
    atomic_store(&r->underrun_frames, 0); atomic_store(&r->paused, 0);
    atomic_store(&r->clock_sequence, 0); atomic_store(&r->clock_frames, 0);
    atomic_store(&r->clock_end_ns, 0);
    atomic_store(&r->finished, 0);
}
void bw_ring_finish(BWAudioRing *r) { atomic_store_explicit(&r->finished, 1, memory_order_release); }
void bw_ring_gain(BWAudioRing *r, float gain) {
    if (!isfinite(gain)) gain = 0;
    if (gain < 0) gain = 0;
    if (gain > 1) gain = 1;
    uint32_t bits; memcpy(&bits, &gain, sizeof bits);
    atomic_store_explicit(&r->gain_bits, bits, memory_order_relaxed);
}
uint64_t bw_ring_queued(const BWAudioRing *r) {
    // Producer-side query: acquire read before inspecting its own write counter.
    uint64_t read = atomic_load_explicit(&r->read, memory_order_acquire);
    return atomic_load_explicit(&r->written, memory_order_relaxed) - read;
}
uint32_t bw_ring_write(BWAudioRing *r, const float *samples, uint32_t frames) {
    uint64_t write = atomic_load_explicit(&r->written, memory_order_relaxed);
    uint64_t read = atomic_load_explicit(&r->read, memory_order_acquire);
    uint64_t space = r->capacity - (write - read);
    if (frames > space) frames = (uint32_t)space;
    const uint32_t width = r->channels;
    for (uint32_t i = 0; i < frames; ++i) {
        size_t slot = (size_t)((write + i) % r->capacity) * width;
        for (uint32_t c = 0; c < width; ++c) r->samples[slot + c] = samples ? samples[(size_t)i * width + c] : 0;
    }
    atomic_store_explicit(&r->written, write + frames, memory_order_release);
    return frames;
}
uint32_t bw_ring_render(BWAudioRing *r, float *output, uint32_t frames) {
    memset(output, 0, (size_t)frames * r->channels * sizeof(float));
    if (atomic_load_explicit(&r->paused, memory_order_acquire)) return 0;
    uint32_t finished = atomic_load_explicit(&r->finished, memory_order_acquire);
    uint64_t read = atomic_load_explicit(&r->read, memory_order_relaxed);
    uint64_t write = atomic_load_explicit(&r->written, memory_order_acquire);
    uint32_t copied = frames;
    if ((uint64_t)copied > write - read) copied = (uint32_t)(write - read);
    uint32_t bits = atomic_load_explicit(&r->gain_bits, memory_order_relaxed);
    float gain; memcpy(&gain, &bits, sizeof gain);
    const uint32_t width = r->channels;
    for (uint32_t i = 0; i < copied; ++i) {
        size_t slot = (size_t)((read + i) % r->capacity) * width;
        for (uint32_t c = 0; c < width; ++c) output[(size_t)i * width + c] = r->samples[slot + c] * gain;
    }
    atomic_store_explicit(&r->read, read + copied, memory_order_release);
    if (copied < frames && !finished) {
        atomic_fetch_add_explicit(&r->underrun_frames, frames - copied, memory_order_relaxed);
        atomic_fetch_add_explicit(&r->underrun_total_frames, frames - copied, memory_order_relaxed);
        atomic_fetch_add_explicit(&r->underrun_callbacks, 1, memory_order_relaxed);
    }
    return copied;
}
void bw_ring_clock_publish(BWAudioRing *r, uint64_t end_ns) {
    // All snapshot fields are atomic; SC sequencing makes the consistency check
    // valid without racing on ordinary C storage. This is the sole writer.
    atomic_fetch_add(&r->clock_sequence, 1);
    atomic_store(&r->clock_frames, atomic_load_explicit(&r->read, memory_order_relaxed));
    atomic_store(&r->clock_end_ns, end_ns);
    atomic_fetch_add(&r->clock_sequence, 1);
}
double bw_ring_position(const BWAudioRing *r, uint64_t now_ns, double rate) {
    uint64_t before, after, frames, end;
    do {
        before = atomic_load(&r->clock_sequence);
        frames = atomic_load(&r->clock_frames);
        end = atomic_load(&r->clock_end_ns);
        after = atomic_load(&r->clock_sequence);
    } while ((before & 1) || before != after);
    double audible = (double)frames;
    if (end > now_ns) audible -= (double)(end - now_ns) * rate / 1e9;
    return audible < 0 ? 0 : audible;
}
