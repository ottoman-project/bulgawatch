#ifndef BULGAWATCH_LINUX_H
#define BULGAWATCH_LINUX_H
#include "window.h"
#include <fcntl.h>
typedef struct { BWOverlayImage *images; uint8_t *bytes; size_t size; uint64_t version; int32_t count, width, height; } Masks;
typedef struct { BWOsdPrimitive *items; int32_t count; } Shapes;
int32_t bw_linux_fail(const char *message);
int bw_linux_write_png(const uint8_t *pixels, int width, int height, const char *folder, const char *name);
void *bw_draw_open(void);
void bw_draw_close(void *painter);
int32_t bw_draw_prepare(void *painter, const video_Main_ColorParameters *color, const video_Main_ToneParameters *tone,
    int32_t width, int32_t height, int32_t stride, int32_t filter, int32_t dither, int32_t threads);
int32_t bw_draw_video(void *painter, const uint8_t *pixels, uint8_t *target);
void bw_draw_masks(void *painter, uint8_t *target, int32_t stride, int32_t width, int32_t height, const BWOverlayImage *images, int32_t count, float opacity);
void bw_draw_shapes(void *painter, uint8_t *target, int32_t stride, int32_t width, int32_t height, const BWOsdPrimitive *items, int32_t count, float opacity);
#endif
