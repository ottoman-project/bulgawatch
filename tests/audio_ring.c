#include "audio_ring.h"
#include <assert.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <stdio.h>
static void *produce(void *context) {
    BWAudioRing *r = context;
    for (uint32_t i = 0; i < 100000; ++i) {
        float pair[2] = {(float)i, -(float)i};
        while (bw_ring_write(r, pair, 1) == 0) sched_yield();
    }
    return NULL;
}

static void widths(void) {
    for (uint32_t n = 1; n <= 8; ++n) {
        BWAudioRing r; float in[5 * 8], out[7 * 8]; uint32_t next = 0, seen = 0;
        assert(bw_ring_init(&r, 6, n) == 0);
        for (int turn = 0; turn < 50; ++turn) {
            for (uint32_t i = 0; i < 5 * n; ++i) in[i] = (float)(next * n + i);
            next += bw_ring_write(&r, in, 1 + turn % 5);
            uint32_t got = bw_ring_render(&r, out, 1 + turn % 7);
            for (uint32_t i = 0; i < got * n; ++i) assert(out[i] == (float)(seen * n + i));
            seen += got;
        }
        assert(seen > 100); bw_ring_destroy(&r);
    }
    BWAudioRing r; assert(bw_ring_init(&r, 6, 0) && bw_ring_init(&r, 6, 9));
}
int main(void) {
    widths();
    BWAudioRing ring;
    assert(bw_ring_init(&ring, 8, 2) == 0);
    float source[24], out[24];
    for (int i = 0; i < 24; ++i) source[i] = (float)i;
    assert(bw_ring_write(&ring, source, 12) == 8);
    assert(bw_ring_render(&ring, out, 5) == 5);
    for (int i = 0; i < 10; ++i) assert(out[i] == source[i]);
    assert(bw_ring_write(&ring, source + 16, 4) == 4);
    assert(bw_ring_render(&ring, out, 9) == 7);
    for (int i = 0; i < 14; ++i) assert(out[i] == source[i + 10]);
    for (int i = 14; i < 18; ++i) assert(out[i] == 0);
    assert(atomic_load(&ring.underrun_frames) == 2);
    assert(atomic_load(&ring.underrun_total_frames) == 2);
    assert(atomic_load(&ring.underrun_callbacks) == 1);
    bw_ring_reset(&ring);
    assert(atomic_load(&ring.underrun_frames) == 0);
    assert(atomic_load(&ring.underrun_total_frames) == 2);
    assert(bw_ring_write(&ring, source, 4) == 4);
    atomic_store(&ring.paused, 1);
    assert(bw_ring_render(&ring, out, 4) == 0 && bw_ring_queued(&ring) == 4);
    assert(atomic_load(&ring.underrun_total_frames) == 2);
    atomic_store(&ring.paused, 0);
    bw_ring_gain(&ring, 0.5f);
    assert(bw_ring_render(&ring, out, 4) == 4);
    for (int i = 0; i < 8; ++i) assert(out[i] == source[i] * 0.5f);
    bw_ring_clock_publish(&ring, 1000000000);
    assert(fabs(bw_ring_position(&ring, 998000000, 1000) - 2) < 1e-9);
    assert(bw_ring_position(&ring, 1001000000, 1000) == 4);
    bw_ring_reset(&ring);
    assert(bw_ring_write(&ring, source, 3) == 3);
    bw_ring_finish(&ring);
    assert(bw_ring_render(&ring, out, 8) == 3);
    for (int i = 6; i < 16; ++i) assert(out[i] == 0);
    assert(bw_ring_render(&ring, out, 8) == 0);
    assert(atomic_load(&ring.underrun_total_frames) == 2);
    assert(atomic_load(&ring.underrun_callbacks) == 1);
    bw_ring_reset(&ring);
    assert(bw_ring_render(&ring, out, 3) == 0);
    assert(atomic_load(&ring.underrun_frames) == 3);
    assert(atomic_load(&ring.underrun_total_frames) == 5);
    assert(atomic_load(&ring.underrun_callbacks) == 2);
    bw_ring_reset(&ring);
    bw_ring_gain(&ring, 1);
    pthread_t producer;
    assert(pthread_create(&producer, NULL, produce, &ring) == 0);
    uint32_t next = 0;
    while (next < 100000) {
        uint32_t count = bw_ring_render(&ring, out, 7);
        for (uint32_t i = 0; i < count; ++i, ++next) {
            assert(out[i * 2] == (float)next);
            assert(out[i * 2 + 1] == -(float)next);
        }
        if (!count) sched_yield();
    }
    assert(pthread_join(producer, NULL) == 0);
    assert(bw_ring_queued(&ring) == 0);
    bw_ring_destroy(&ring);
    puts("ring wrap, underrun, pause, gain, clock, and 100000-frame concurrent transfer passed");
}
