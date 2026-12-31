#include <errno.h>
#include <execinfo.h>
#include <fcntl.h>
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>
#include <mach/mach.h>
#include <malloc/malloc.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <unistd.h>

static int output = -1;
static intptr_t slide;
static uintptr_t text_start, text_end;
static size_t page_size;
static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local bool recording;
static const size_t threshold = 65536;

typedef struct {
    void *pointer;
    size_t size;
} Allocation;

static Allocation *live;
static size_t count, capacity;
static uint64_t peak_rss;

__attribute__((constructor)) static void configure(void) {
    const char *path = getenv("BW_ALLOC_LOG");
    if (!path) return;
    for (uint32_t i = 0; i < _dyld_image_count(); ++i) {
        const struct mach_header_64 *header = (const void *)_dyld_get_image_header(i);
        if (header->filetype != MH_EXECUTE) continue;
        unsigned long size = 0;
        slide = _dyld_get_image_vmaddr_slide(i);
        text_start = (uintptr_t)getsectiondata(header, "__TEXT", "__text", &size);
        text_end = text_start + size;
        break;
    }
    page_size = (size_t)getpagesize();
    output = open(path, O_CREAT | O_EXCL | O_WRONLY, 0600);
    if (!text_start || output < 0) abort();
}

static void emit(const char *line, size_t length) {
    while (length) {
        ssize_t wrote = write(output, line, length);
        if (wrote < 0 && errno == EINTR) continue;
        if (wrote <= 0) abort();
        line += wrote;
        length -= (size_t)wrote;
    }
}

static size_t resident_bytes(Allocation a) {
    uintptr_t first = (uintptr_t)a.pointer, end = first + a.size;
    uintptr_t page = first - first % page_size;
    size_t result = 0;
    while (page < end) {
        char state[256];
        size_t pages = (end - page + page_size - 1) / page_size;
        if (pages > sizeof state) pages = sizeof state;
        if (mincore((void *)page, pages * page_size, state)) abort();
        for (size_t i = 0; i < pages; ++i, page += page_size) {
            if (state[i] & MINCORE_INCORE) {
                uintptr_t start = page < first ? first : page;
                uintptr_t stop = page + page_size < end ? page + page_size : end;
                result += stop - start;
            }
        }
    }
    return result;
}

static void sample_peak(void) {
    struct mach_task_basic_info info;
    mach_msg_type_number_t size = MACH_TASK_BASIC_INFO_COUNT;
    if (task_info(mach_task_self(), MACH_TASK_BASIC_INFO, (task_info_t)&info, &size) != KERN_SUCCESS) abort();
    if (info.resident_size <= peak_rss) return;
    peak_rss = info.resident_size;
    size_t resident = 0;
    for (size_t i = 0; i < count; ++i) resident += resident_bytes(live[i]);
    char line[96];
    int length = snprintf(line, sizeof line, "R %llu %zu\n", info.resident_size, resident);
    emit(line, (size_t)length);
}

static void allocated(void *pointer, size_t size, uintptr_t caller) {
    if (output < 0 || recording || !pointer || size < threshold || caller < text_start || caller >= text_end) return;
    recording = true;
    void *frames[36];
    int depth = backtrace(frames, 36);
    char line[1024];
    int length = snprintf(line, sizeof line, "+ %p %zu", pointer, size);
    int prefix = length;
    for (int i = 0; i < depth; ++i) {
        uintptr_t pc = (uintptr_t)frames[i];
        if (pc > text_start && pc < text_end)
            length += snprintf(line + length, sizeof line - length, " %lx", (unsigned long)(pc - slide - 1));
    }
    if (length > prefix) {
        line[length++] = '\n';
        pthread_mutex_lock(&lock);
        if (count == capacity) {
            capacity = capacity ? 2 * capacity : 64;
            live = realloc(live, capacity * sizeof *live);
            if (!live) abort();
        }
        live[count++] = (Allocation){pointer, size};
        emit(line, (size_t)length);
        sample_peak();
        pthread_mutex_unlock(&lock);
    }
    recording = false;
}

static void *track_malloc(size_t size) {
    void *p = malloc(size);
    allocated(p, size, (uintptr_t)__builtin_return_address(0));
    return p;
}
static void *track_calloc(size_t n, size_t size) {
    void *p = calloc(n, size);
    if (p) allocated(p, n * size, (uintptr_t)__builtin_return_address(0));
    return p;
}
static int track_aligned(void **p, size_t alignment, size_t size) {
    int rc = posix_memalign(p, alignment, size);
    if (!rc) allocated(*p, size, (uintptr_t)__builtin_return_address(0));
    return rc;
}
static void track_free(void *p) {
    if (output >= 0 && !recording && p && malloc_size(p) >= threshold) {
        recording = true;
        pthread_mutex_lock(&lock);
        for (size_t i = 0; i < count; ++i) {
            if (live[i].pointer != p) continue;
            sample_peak();
            live[i] = live[--count];
            char line[64];
            int length = snprintf(line, sizeof line, "- %p\n", p);
            emit(line, (size_t)length);
            break;
        }
        pthread_mutex_unlock(&lock);
        recording = false;
    }
    free(p);
}

#define WRAP(hook, target) __attribute__((used, section("__DATA,__interpose"))) \
    static const struct { void *replacement; void *original; } entry_##hook = {(void *)hook, (void *)target}
WRAP(track_malloc, malloc);
WRAP(track_calloc, calloc);
WRAP(track_aligned, posix_memalign);
WRAP(track_free, free);
