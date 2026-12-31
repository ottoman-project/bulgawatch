#ifndef BULGAWATCH_AUDIO_H
#define BULGAWATCH_AUDIO_H
#include <stdint.h>
#include "status.h"
typedef struct BWAudio BWAudio;
typedef struct BWAudioStatus {
    double position_seconds;
    double queued_seconds;
    double monotonic_seconds;
    double latency_seconds;
    uint64_t underrun_frames;
    uint64_t underrun_total_frames;
    uint64_t underrun_callbacks;
    int32_t sample_rate;
    int32_t started;
    int32_t error;
    uint32_t layout;
    int32_t moved;
} BWAudioStatus;
BWAudio *bw_audio_open(uint32_t layout);
int32_t bw_audio_reopen(BWAudio *audio);
void bw_audio_close(BWAudio *audio);
int32_t bw_audio_start(BWAudio *audio);
int32_t bw_audio_stop(BWAudio *audio);
int32_t bw_audio_reset(BWAudio *audio);
void bw_audio_finish(BWAudio *audio);
void bw_audio_pause(BWAudio *audio, int32_t paused);
void bw_audio_volume(BWAudio *audio, float volume);
uint32_t bw_audio_write(BWAudio *audio, const float *samples, uint32_t frames);
BWAudioStatus bw_audio_status(BWAudio *audio);
const char *bw_audio_error(void);
#endif
