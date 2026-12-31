#ifndef BULGAWATCH_AUDIO_LAYOUT_H
#define BULGAWATCH_AUDIO_LAYOUT_H
#include <CoreAudio/CoreAudio.h>
#include <stdint.h>
enum { BW_STEREO = 0x3, BW_BACKS = 0x30, BW_SIDES = 0x600, BW_MAX_CHANNELS = 8 };
static inline uint32_t bw_channel_count(uint32_t mask) { return (uint32_t)__builtin_popcount(mask); }

static inline uint32_t bw_speaker(AudioChannelLabel label, int rears) {
    switch (label) {
    case kAudioChannelLabel_Left: return 0x1;
    case kAudioChannelLabel_Right: return 0x2;
    case kAudioChannelLabel_Center: return 0x4;
    case kAudioChannelLabel_LFEScreen: return 0x8;
    case kAudioChannelLabel_LeftSurround: return rears ? 0x200 : 0x10;
    case kAudioChannelLabel_RightSurround: return rears ? 0x400 : 0x20;
    case kAudioChannelLabel_LeftCenter: return 0x40;
    case kAudioChannelLabel_RightCenter: return 0x80;
    case kAudioChannelLabel_CenterSurround: return 0x100;
    case kAudioChannelLabel_LeftSurroundDirect: return 0x200;
    case kAudioChannelLabel_RightSurroundDirect: return 0x400;
    case kAudioChannelLabel_RearSurroundLeft: return 0x10;
    case kAudioChannelLabel_RearSurroundRight: return 0x20;
    default: return 0;
    }
}

static inline uint32_t bw_device_speakers(const AudioChannelDescription *channels, uint32_t count, uint32_t *speakers) {
    int rears = 0; uint32_t mask = 0;
    for (uint32_t i = 0; i < count; ++i) rears |= channels[i].mChannelLabel == kAudioChannelLabel_RearSurroundLeft;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t speaker = bw_speaker(channels[i].mChannelLabel, rears);
        speakers[i] = (mask & speaker) ? 0 : speaker;
        mask |= speaker;
    }
    if ((mask & BW_STEREO) != BW_STEREO || bw_channel_count(mask) > BW_MAX_CHANNELS) return BW_STEREO;
    return mask;
}

static inline void bw_channel_map(uint32_t mask, const uint32_t *speakers, int labeled, uint32_t count, SInt32 *map) {
    for (uint32_t i = 0; i < count; ++i) {
        if (!labeled) { map[i] = i < bw_channel_count(mask) ? (SInt32)i : -1; continue; }
        uint32_t speaker = speakers[i];
        // Side and back speakers stand in for each other when only one pair exists.
        if (!(mask & speaker)) {
            if ((speaker & BW_BACKS) && !(mask & BW_BACKS)) speaker <<= 5;
            else if ((speaker & BW_SIDES) && !(mask & BW_SIDES)) speaker >>= 5;
        }
        map[i] = (mask & speaker) ? (SInt32)bw_channel_count(mask & (speaker - 1)) : -1;
    }
}
#endif
