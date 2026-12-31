#ifndef BULGAWATCH_NOW_PLAYING_H
#define BULGAWATCH_NOW_PLAYING_H
#include <stdint.h>
typedef struct BWEvent { int32_t kind; double x, y; } BWEvent;
void bw_media_open(void);
void bw_media_video(const char *title, double duration, int32_t previous, int32_t next);
// Call on changes only: the system advances the position by itself. The rate is
// zero while buffering, although playback is not paused.
void bw_media_state(double position, double rate, int32_t playing);
BWEvent bw_media_poll(void);
void bw_media_close(void);
#endif
