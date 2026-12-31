#include "audio_layout.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>
enum { L = kAudioChannelLabel_Left, R = kAudioChannelLabel_Right, C = kAudioChannelLabel_Center, W = kAudioChannelLabel_LFEScreen,
    LS = kAudioChannelLabel_LeftSurround, RS = kAudioChannelLabel_RightSurround,
    LB = kAudioChannelLabel_RearSurroundLeft, RB = kAudioChannelLabel_RearSurroundRight };
static void check(const AudioChannelLabel *labels, uint32_t count, uint32_t mask, const SInt32 *map) {
    AudioChannelDescription d[8]; uint32_t speakers[8]; SInt32 got[8]; memset(d, 0, sizeof d);
    for (uint32_t i = 0; i < count; ++i) d[i].mChannelLabel = labels[i];
    assert(bw_device_speakers(d, count, speakers) == mask);
    if (map) { bw_channel_map(mask, speakers, 1, count, got); assert(!memcmp(got, map, count * sizeof *map)); }
}
int main(void) {
    check((AudioChannelLabel[]){L, R}, 2, 0x3, NULL);
    check((AudioChannelLabel[]){L, R, W, C, LS, RS}, 6, 0x3f, (SInt32[]){0, 1, 3, 2, 4, 5});
    check((AudioChannelLabel[]){L, C, R, LS, RS, W}, 6, 0x3f, (SInt32[]){0, 2, 1, 4, 5, 3});
    check((AudioChannelLabel[]){L, R, C, W, LS, RS, LB, RB}, 8, 0x63f, (SInt32[]){0, 1, 2, 3, 6, 7, 4, 5});
    check((AudioChannelLabel[]){L, R, 0, 0, LS, RS}, 6, 0x33, (SInt32[]){0, 1, -1, -1, 2, 3});
    check((AudioChannelLabel[]){kAudioChannelLabel_Discrete_0, kAudioChannelLabel_Discrete_1, kAudioChannelLabel_Discrete_2, 0}, 4, 0x3, NULL);
    uint32_t none[8] = {0}; SInt32 map[8];
    bw_channel_map(0x3f, none, 0, 8, map);
    assert(!memcmp(map, (SInt32[]){0, 1, 2, 3, 4, 5, -1, -1}, sizeof map));
    bw_channel_map(0x60f, (uint32_t[]){1, 2, 4, 8, 0x10, 0x20}, 1, 6, map);
    assert(!memcmp(map, (SInt32[]){0, 1, 2, 3, 4, 5}, 6 * sizeof *map));
    puts("device labels, HDMI and film order, rear pairs, discrete outputs and forced layouts passed");
}
