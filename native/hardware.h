#ifndef BULGAWATCH_HARDWARE_H
#define BULGAWATCH_HARDWARE_H
#include <libavcodec/avcodec.h>
#include <libavutil/frame.h>

int32_t bw_hardware_attach(AVCodecContext *codec, int32_t all);
int32_t bw_hardware_refused(const AVCodecContext *codec);
void bw_hardware_detach(AVCodecContext *codec, int32_t broken);
void *bw_hardware_surface(AVCodecContext *codec, AVFrame *frame, int32_t *deep);
// Makes the samples of a hardware frame readable. The frame to read into is reused,
// except on macOS, where it borrows the memory of the hardware frame until it is unreferenced.
int32_t bw_hardware_read(AVFrame *to, const AVFrame *from);
#endif
