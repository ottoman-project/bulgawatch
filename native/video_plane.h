#ifndef BULGAWATCH_VIDEO_PLANE_H
#define BULGAWATCH_VIDEO_PLANE_H
#include "window.h"
#include <stddef.h>
#include <string.h>

static inline size_t bw_video_plane_size(const BWVideoFrame *frame, int plane) {
    if (!frame || plane < 0 || plane > 2) return 0;
    const video_Main_ColorParameters *p = &frame->color;
    int64_t width = plane ? p->chroma_width : p->width;
    int64_t height = plane ? p->chroma_height : p->height;
    if (width < 1 || height < 1 || width > 16384 || height > 16384 ||
        (p->sample_bytes != 1 && p->sample_bytes != 2)) return 0;
    return (size_t)width * height * p->sample_bytes;
}
static inline int bw_video_copy_plane(void *destination, size_t capacity,
                                      const BWVideoFrame *frame, int plane) {
    size_t bytes = bw_video_plane_size(frame, plane);
    if (!bytes || !destination || capacity < bytes || !frame->planes[plane]) return BW_FAILED;
    const video_Main_ColorParameters *p = &frame->color;
    size_t height = plane ? p->chroma_height : p->height;
    size_t row_bytes = bytes / height;
    int64_t stride = frame->strides[plane];
    if ((uint64_t)(stride < 0 ? -stride : stride) < row_bytes) return BW_FAILED;
    for (size_t row = 0; row < height; ++row)
        memcpy((uint8_t *)destination + row * row_bytes,
               frame->planes[plane] + (ptrdiff_t)row * stride, row_bytes);
    return 0;
}
#endif
