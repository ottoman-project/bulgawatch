#include <stdint.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

typedef struct {
    uint64_t begin, end;
    int64_t kind, gate, value, extra, actor;
} Event;
typedef struct Chunk {
    struct Chunk *next;
    size_t used;
    Event events[1024];
} Chunk;

static _Atomic(Chunk *) chunks;
static _Thread_local Chunk *local;
static _Atomic int64_t next_gate;
static _Thread_local int64_t actor;
void bw_row_actor(int64_t gate) { actor = gate; }

uint64_t bw_row_now(void) { return clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }
uint64_t bw_row_decode_clock(void) { return bw_row_now(); }
int64_t bw_row_gate(void) { return 1 + atomic_fetch_add_explicit(&next_gate, 1, memory_order_relaxed); }
uint64_t bw_worker_cpu(void) { return clock_gettime_nsec_np(CLOCK_THREAD_CPUTIME_ID); }
int64_t bw_worker_id(void) {
    static _Thread_local int64_t id;
    if (!id) id = bw_row_gate();
    return id;
}

void bw_row_event(int64_t kind, int64_t gate, int64_t value, int64_t extra,
                  uint64_t begin, uint64_t end) {
    if (!local || local->used == 1024) {
        Chunk *chunk = malloc(sizeof(*chunk));
        if (!chunk) abort();
        chunk->used = 0;
        chunk->next = atomic_load_explicit(&chunks, memory_order_relaxed);
        while (!atomic_compare_exchange_weak_explicit(&chunks, &chunk->next, chunk,
                    memory_order_release, memory_order_relaxed)) {}
        local = chunk;
    }
    local->events[local->used++] = (Event){begin, end, kind, gate, value, extra, actor};
}

void bw_row_dump(void) {
    const char *path = getenv("BULGA_ROW_TRACE");
    if (!path) return;
    FILE *out = fopen(path, "wb");
    if (!out) abort();
    for (Chunk *chunk = atomic_load(&chunks); chunk; chunk = chunk->next) {
        if (fwrite(chunk->events, sizeof(Event), chunk->used, out) != chunk->used) abort();
    }
    if (fclose(out)) abort();
}

#ifdef BW_COMPARE_CADENCE
static int64_t cadence;
__attribute__((constructor)) static void select_cadence(void) {
    const char *s = getenv("BULGA_ROW_STEP");
    if (!s || (s[0] != '1' && s[0] != '2') || s[1]) abort();
    cadence = s[0] - '0';
}
int64_t bw_row_step(void) { return cadence; }
#endif

#ifdef BW_COMPARE_COMPACT
static int64_t compact;
__attribute__((constructor)) static void select_queue(void) {
    const char *s = getenv("BW_COMPACT");
    if (!s || s[0] < '0' || s[0] > '2' || s[1]) abort();
    compact = s[0] - '0';
}
int64_t bw_compact(void) { return compact; }
#endif
