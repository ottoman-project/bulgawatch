#include "audio.h"
#include "audio_layout.h"
#include "audio_ring.h"
#include <AudioToolbox/AudioToolbox.h>
#include <CoreAudio/CoreAudio.h>
#include <CoreAudio/HostTime.h>
#include <mach/mach_time.h>
#include <math.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct BWAudio {
    AudioUnit unit;
    AudioDeviceID device;
    BWAudioRing ring;
    double rate, latency_seconds, fallback_seconds, last_position;
    int initialized, started, listening;
    uint32_t wanted, layout;
    uint32_t seen_events;
    _Atomic int callback_error;
};
static _Thread_local char error_text[512];
const char *bw_audio_error(void) { return error_text; }
static int fail(const char *operation, OSStatus code) {
    snprintf(error_text, sizeof error_text, "%s failed (%d)", operation, (int)code);
    return BW_FAILED;
}
static uint64_t now_ns(void) { return AudioConvertHostTimeToNanos(mach_absolute_time()); }
static OSStatus get(AudioObjectID object, AudioObjectPropertySelector selector,
                    AudioObjectPropertyScope scope, void *data, UInt32 *size) {
    AudioObjectPropertyAddress address = {selector, scope, kAudioObjectPropertyElementMain};
    return AudioObjectGetPropertyData(object, &address, 0, NULL, size, data);
}
static uint32_t property_frames(AudioObjectID object, AudioObjectPropertySelector selector,
                                AudioObjectPropertyScope scope) {
    UInt32 value = 0, size = sizeof value;
    if (get(object, selector, scope, &value, &size) != noErr) return 0;
    return value;
}
static OSStatus render_audio(void *context, AudioUnitRenderActionFlags *flags,
    const AudioTimeStamp *timestamp, UInt32 bus, UInt32 frames, AudioBufferList *buffers) {
    (void)flags; (void)bus;
    BWAudio *audio = context;
    if (!buffers || buffers->mNumberBuffers != 1 || buffers->mBuffers[0].mNumberChannels != audio->ring.channels ||
        !buffers->mBuffers[0].mData || buffers->mBuffers[0].mDataByteSize < (uint64_t)frames * audio->ring.channels * sizeof(float)) {
        if (buffers) for (UInt32 i = 0; i < buffers->mNumberBuffers; ++i)
            if (buffers->mBuffers[i].mData) memset(buffers->mBuffers[i].mData, 0, buffers->mBuffers[i].mDataByteSize);
        atomic_store_explicit(&audio->callback_error, BW_FAILED, memory_order_relaxed);
        return noErr;
    }
    uint32_t copied = bw_ring_render(&audio->ring, buffers->mBuffers[0].mData, frames);
    if (copied) {
        uint64_t first;
        if (timestamp && (timestamp->mFlags & kAudioTimeStampHostTimeValid)) {
            // Output timestamps already include the IO buffer/safety scheduling
            // offset. Device and stream presentation latency are additional.
            first = AudioConvertHostTimeToNanos(timestamp->mHostTime) + (uint64_t)(audio->latency_seconds * 1e9);
        } else first = now_ns() + (uint64_t)((audio->latency_seconds + audio->fallback_seconds) * 1e9);
        bw_ring_clock_publish(&audio->ring, first + (uint64_t)((double)copied / audio->rate * 1e9));
    }
    return noErr;
}
static const AudioObjectPropertyAddress default_device = {kAudioHardwarePropertyDefaultOutputDevice,
    kAudioObjectPropertyScopeGlobal, kAudioObjectPropertyElementMain};
static const AudioObjectPropertyAddress preferred_layout = {kAudioDevicePropertyPreferredChannelLayout,
    kAudioObjectPropertyScopeOutput, kAudioObjectPropertyElementMain};
// CoreAudio may still deliver a notification while an output closes, so the
// callback touches only this process-wide count.
static _Atomic uint32_t device_events;
static OSStatus device_changed(AudioObjectID object, UInt32 count, const AudioObjectPropertyAddress *addresses, void *context) {
    (void)object; (void)count; (void)addresses; (void)context;
    atomic_fetch_add_explicit(&device_events, 1, memory_order_release);
    return noErr;
}
static uint32_t device_channels(AudioDeviceID device) {
    AudioObjectPropertyAddress address = {kAudioDevicePropertyStreamConfiguration, kAudioObjectPropertyScopeOutput, kAudioObjectPropertyElementMain};
    UInt32 size = 0, total = 0;
    if (AudioObjectGetPropertyDataSize(device, &address, 0, NULL, &size) || size < sizeof(AudioBufferList)) return 0;
    AudioBufferList *list = malloc(size);
    if (!list) return 0;
    if (AudioObjectGetPropertyData(device, &address, 0, NULL, &size, list) == noErr)
        for (UInt32 i = 0; i < list->mNumberBuffers; ++i) total += list->mBuffers[i].mNumberChannels;
    free(list);
    return total;
}
enum { MAX_DEVICE_CHANNELS = 64 };
typedef struct { uint32_t mask, count, speakers[MAX_DEVICE_CHANNELS]; int labeled; } Speakers;
static Speakers device_layout(AudioDeviceID device) {
    Speakers result = {.mask = BW_STEREO, .count = device_channels(device)};
    UInt32 size = 0;
    if (result.count <= 2 || result.count > MAX_DEVICE_CHANNELS ||
        AudioObjectGetPropertyDataSize(device, &preferred_layout, 0, NULL, &size) || size < offsetof(AudioChannelLayout, mChannelDescriptions)) return result;
    AudioChannelLayout *layout = calloc(1, size);
    if (!layout) return result;
    if (AudioObjectGetPropertyData(device, &preferred_layout, 0, NULL, &size, layout) == noErr) {
        AudioChannelLayoutTag tag = layout->mChannelLayoutTag;
        if (tag != kAudioChannelLayoutTag_UseChannelDescriptions) {
            int bitmap = tag == kAudioChannelLayoutTag_UseChannelBitmap;
            AudioFormatPropertyID property = bitmap ? kAudioFormatProperty_ChannelLayoutForBitmap : kAudioFormatProperty_ChannelLayoutForTag;
            UInt32 bits = layout->mChannelBitmap; const void *name = bitmap ? (const void *)&bits : (const void *)&tag;
            AudioChannelLayout *full = NULL;
            if (AudioFormatGetPropertyInfo(property, 4, name, &size) == noErr && (full = calloc(1, size)) != NULL &&
                AudioFormatGetProperty(property, 4, name, &size, full) != noErr) { free(full); full = NULL; }
            free(layout); layout = full;
        }
        if (layout && layout->mNumberChannelDescriptions >= 2 && layout->mNumberChannelDescriptions <= result.count &&
            size >= offsetof(AudioChannelLayout, mChannelDescriptions) + layout->mNumberChannelDescriptions * sizeof(AudioChannelDescription)) {
            result.mask = bw_device_speakers(layout->mChannelDescriptions, layout->mNumberChannelDescriptions, result.speakers);
            result.labeled = result.mask != BW_STEREO;
        }
    }
    free(layout);
    return result;
}

static uint32_t choose_layout(uint32_t wanted, const Speakers *device) {
    return wanted && (wanted == BW_STEREO || bw_channel_count(wanted) <= device->count) ? wanted : device->mask;
}
static void listen(BWAudio *a, int enable) {
    if (enable == a->listening) return;
    a->listening = enable;
    OSStatus (*change)(AudioObjectID, const AudioObjectPropertyAddress *, AudioObjectPropertyListenerProc, void *) =
        enable ? AudioObjectAddPropertyListener : AudioObjectRemovePropertyListener;
    change(kAudioObjectSystemObject, &default_device, device_changed, NULL);
    change(a->device, &preferred_layout, device_changed, NULL);
}
static void shut(BWAudio *a) {
    if (a->unit) {
        AudioOutputUnitStop(a->unit);
        if (a->initialized) AudioUnitUninitialize(a->unit);
        AudioComponentInstanceDispose(a->unit);
    }
    listen(a, 0);
    a->unit = NULL; a->initialized = a->started = 0; a->last_position = 0;
    bw_ring_destroy(&a->ring);
}
static int32_t configure(BWAudio *a) {
    atomic_store(&a->callback_error, 0);
    a->seen_events = atomic_load_explicit(&device_events, memory_order_acquire);
    AudioComponentDescription desc = {kAudioUnitType_Output, kAudioUnitSubType_DefaultOutput,
                                     kAudioUnitManufacturer_Apple, 0, 0};
    AudioComponent component = AudioComponentFindNext(NULL, &desc);
    if (!component) { fail("DefaultOutput component lookup", BW_FAILED); goto error; }
    OSStatus result = AudioComponentInstanceNew(component, &a->unit);
    if (result) { fail("AudioComponentInstanceNew", result); goto error; }
    UInt32 size = sizeof a->device;
    result = AudioUnitGetProperty(a->unit, kAudioOutputUnitProperty_CurrentDevice,
                                 kAudioUnitScope_Global, 0, &a->device, &size);
    if (result || a->device == kAudioObjectUnknown) { fail("current audio device", result); goto error; }
    listen(a, 1);
    Speakers speakers = device_layout(a->device);
    a->layout = choose_layout(a->wanted, &speakers);
    const uint32_t channels = bw_channel_count(a->layout);
    size = sizeof a->rate;
    result = get(a->device, kAudioDevicePropertyNominalSampleRate, kAudioObjectPropertyScopeGlobal, &a->rate, &size);
    if (result || !isfinite(a->rate) || a->rate < 8000 || a->rate > 384000 || floor(a->rate) != a->rate) {
        fail("audio sample rate", result); goto error;
    }
    uint32_t device_latency = property_frames(a->device, kAudioDevicePropertyLatency, kAudioObjectPropertyScopeOutput);
    uint32_t stream_latency = 0;
    AudioObjectPropertyAddress address = {kAudioDevicePropertyStreams, kAudioObjectPropertyScopeOutput, kAudioObjectPropertyElementMain};
    size = 0;
    if (AudioObjectGetPropertyDataSize(a->device, &address, 0, NULL, &size) == noErr && size) {
        AudioStreamID *streams = malloc(size);
        if (!streams) { fail("audio streams allocation", BW_FAILED); goto error; }
        if (AudioObjectGetPropertyData(a->device, &address, 0, NULL, &size, streams) == noErr)
            for (UInt32 i = 0; i < size / sizeof *streams; ++i) {
                uint32_t latency = property_frames(streams[i], kAudioStreamPropertyLatency, kAudioObjectPropertyScopeGlobal);
                if (latency > stream_latency) stream_latency = latency;
            }
        free(streams);
    }
    a->latency_seconds = ((double)device_latency + stream_latency) / a->rate;
    a->fallback_seconds = ((double)property_frames(a->device, kAudioDevicePropertySafetyOffset, kAudioObjectPropertyScopeOutput) +
        property_frames(a->device, kAudioDevicePropertyBufferFrameSize, kAudioObjectPropertyScopeGlobal)) / a->rate;
    if (bw_ring_init(&a->ring, (uint32_t)a->rate * 2, channels)) { fail("audio ring allocation", BW_FAILED); goto error; }
    AudioStreamBasicDescription format = {0};
    format.mSampleRate = a->rate;
    format.mFormatID = kAudioFormatLinearPCM;
    format.mFormatFlags = kAudioFormatFlagIsFloat | kAudioFormatFlagIsPacked | kAudioFormatFlagsNativeEndian;
    format.mBytesPerPacket = format.mBytesPerFrame = channels * (UInt32)sizeof(float);
    format.mFramesPerPacket = 1; format.mChannelsPerFrame = channels; format.mBitsPerChannel = 32;
    result = AudioUnitSetProperty(a->unit, kAudioUnitProperty_StreamFormat, kAudioUnitScope_Input, 0, &format, sizeof format);
    if (result) { fail("audio stream format", result); goto error; }
    if (a->layout != BW_STEREO) {
        SInt32 map[MAX_DEVICE_CHANNELS];
        bw_channel_map(a->layout, speakers.speakers, speakers.labeled, speakers.count, map);
        result = AudioUnitSetProperty(a->unit, kAudioOutputUnitProperty_ChannelMap, kAudioUnitScope_Output, 0, map, speakers.count * (UInt32)sizeof *map);
        if (result) { fail("audio channel map", result); goto error; }
    }
    AURenderCallbackStruct callback = {render_audio, a};
    result = AudioUnitSetProperty(a->unit, kAudioUnitProperty_SetRenderCallback, kAudioUnitScope_Input, 0, &callback, sizeof callback);
    if (result) { fail("audio callback", result); goto error; }
    result = AudioUnitInitialize(a->unit);
    if (result) { fail("AudioUnitInitialize", result); goto error; }
    a->initialized = 1;
    return 0;
error:
    shut(a);
    return BW_FAILED;
}
BWAudio *bw_audio_open(uint32_t layout) {
    BWAudio *a = calloc(1, sizeof *a);
    if (!a) { fail("audio allocation", BW_FAILED); return NULL; }
    atomic_init(&a->callback_error, 0);
    a->wanted = layout;
    if (configure(a)) { free(a); return NULL; }
    return a;
}
int32_t bw_audio_reopen(BWAudio *a) {
    uint64_t frames = atomic_load(&a->ring.underrun_total_frames), callbacks = atomic_load(&a->ring.underrun_callbacks);
    uint32_t gain = atomic_load(&a->ring.gain_bits);
    shut(a);
    if (configure(a)) return BW_FAILED;
    // Lifetime counters and the volume belong to the session, not the device.
    atomic_store(&a->ring.underrun_total_frames, frames); atomic_store(&a->ring.underrun_callbacks, callbacks);
    atomic_store(&a->ring.gain_bits, gain);
    return 0;
}
// The unit follows the default device by itself. Only a different set of
// speakers needs new samples.
static int32_t moved(BWAudio *a) {
    uint32_t events = atomic_load_explicit(&device_events, memory_order_acquire);
    if (events == a->seen_events) return 0;
    AudioDeviceID device = kAudioObjectUnknown; UInt32 size = sizeof device;
    if (AudioObjectGetPropertyData(kAudioObjectSystemObject, &default_device, 0, NULL, &size, &device) || device == kAudioObjectUnknown) return 0;
    Speakers speakers = device_layout(device);
    if (choose_layout(a->wanted, &speakers) != a->layout || (a->layout != BW_STEREO && device != a->device)) return 1;
    if (device != a->device) { listen(a, 0); a->device = device; listen(a, 1); }
    a->seen_events = events;
    return 0;
}
void bw_audio_close(BWAudio *a) {
    if (!a) return;
    shut(a);
    free(a);
}
int32_t bw_audio_start(BWAudio *a) {
    if (a->started) return 0;
    OSStatus result = AudioOutputUnitStart(a->unit);
    if (result) return fail("AudioOutputUnitStart", result);
    a->started = 1;
    return 0;
}
int32_t bw_audio_stop(BWAudio *a) {
    if (!a->started) return 0;
    OSStatus result = AudioOutputUnitStop(a->unit);
    if (result) return fail("AudioOutputUnitStop", result);
    a->started = 0;
    return 0;
}
int32_t bw_audio_reset(BWAudio *a) {
    if (bw_audio_stop(a) < 0) return BW_FAILED;
    OSStatus result = AudioUnitReset(a->unit, kAudioUnitScope_Global, 0);
    if (result) return fail("AudioUnitReset", result);
    bw_ring_reset(&a->ring);
    a->last_position = 0;
    atomic_store(&a->callback_error, 0);
    return 0;
}
void bw_audio_pause(BWAudio *a, int32_t paused) {
    atomic_store_explicit(&a->ring.paused, paused != 0, memory_order_release);
}
void bw_audio_finish(BWAudio *a) { bw_ring_finish(&a->ring); }
void bw_audio_volume(BWAudio *a, float volume) { bw_ring_gain(&a->ring, volume); }
uint32_t bw_audio_write(BWAudio *a, const float *samples, uint32_t frames) {
    return bw_ring_write(&a->ring, samples, frames);
}
BWAudioStatus bw_audio_status(BWAudio *a) {
    uint64_t time = now_ns();
    double position = bw_ring_position(&a->ring, time, a->rate) / a->rate;
    // An underrun can change the host/media mapping; never regress within an epoch.
    if (position < a->last_position) position = a->last_position;
    a->last_position = position;
    BWAudioStatus result = {position, (double)bw_ring_queued(&a->ring) / a->rate,
        (double)time / 1e9, a->latency_seconds, atomic_load(&a->ring.underrun_frames),
        atomic_load(&a->ring.underrun_total_frames), atomic_load(&a->ring.underrun_callbacks),
        (int32_t)a->rate, a->started, atomic_load_explicit(&a->callback_error, memory_order_relaxed), a->layout, moved(a)};
    return result;
}
