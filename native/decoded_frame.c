#include "hardware_decoder.h"
#include <stdlib.h>
#ifdef __APPLE__
#include <CoreVideo/CoreVideo.h>
#else
#include "linux/shared_picture.h"
#endif

void *bw_hardware_keep(void *surface) {
#ifdef __APPLE__
    CVPixelBufferRetain(surface);
#else
    bw_shared_use(surface);
#endif
    return surface;
}

void bw_hardware_drop(void *surface) {
#ifdef __APPLE__
    CVPixelBufferRelease(surface);
#else
    bw_shared_release(surface);
#endif
}

BWDecodedFrame *bw_frame_alloc(void) { return calloc(1, sizeof(BWDecodedFrame)); }

void bw_frame_clear(BWDecodedFrame *frame) {
    if (frame->surface) {
#ifdef __APPLE__
        if (frame->locked) CVPixelBufferUnlockBaseAddress(frame->surface, kCVPixelBufferLock_ReadOnly);
#endif
        bw_hardware_drop(frame->surface);
    }
    *frame = (BWDecodedFrame){0};
}

void bw_frame_free(BWDecodedFrame **frame) {
    if (!*frame) return;
    bw_frame_clear(*frame);
    free(*frame);
    *frame = NULL;
}
