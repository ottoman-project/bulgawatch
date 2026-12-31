#ifndef BULGAWATCH_HARDWARE_COPY_H
#define BULGAWATCH_HARDWARE_COPY_H
#include "shared_picture.h"
#include <libavutil/frame.h>
typedef struct BWCopier BWCopier;
BWCopier *bw_copier_open(void);
void bw_copier_close(BWCopier *c);
BWSharedPicture *bw_copier_copy(BWCopier *c, AVFrame *frame, int32_t *deep, int *failed);
#endif
