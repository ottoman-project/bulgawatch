#import <MediaPlayer/MediaPlayer.h>
#include <math.h>
#include "window.h"

enum { QUEUE = 16 };
static BWEvent queue[QUEUE];
static int first, count;
static NSMutableArray *targets;
static NSMutableDictionary *info;

static MPRemoteCommandHandlerStatus push(int32_t kind, double x) {
    if (!targets || count == QUEUE) return MPRemoteCommandHandlerStatusCommandFailed;
    queue[(first + count++) % QUEUE] = (BWEvent){kind, x, 0};
    return MPRemoteCommandHandlerStatusSuccess;
}
static void add(MPRemoteCommand *command, int32_t kind) {
    id target = [command addTargetWithHandler:^(MPRemoteCommandEvent *event) {
        double x = [event isKindOfClass:MPChangePlaybackPositionCommandEvent.class]
            ? ((MPChangePlaybackPositionCommandEvent *)event).positionTime : 0;
        return isfinite(x) ? push(kind, x) : MPRemoteCommandHandlerStatusCommandFailed;
    }];
    [targets addObject:@[command, target]];
}
void bw_media_open(void) {
    if (targets) return;
    @autoreleasepool {
        first = count = 0;
        targets = [NSMutableArray new];
        info = [NSMutableDictionary new];
        MPRemoteCommandCenter *center = MPRemoteCommandCenter.sharedCommandCenter;
        add(center.togglePlayPauseCommand, BW_EVENT_PAUSE);
        add(center.playCommand, BW_EVENT_MEDIA_PLAY);
        add(center.pauseCommand, BW_EVENT_MEDIA_PAUSE);
        add(center.nextTrackCommand, BW_EVENT_NEXT);
        add(center.previousTrackCommand, BW_EVENT_PREVIOUS);
        add(center.changePlaybackPositionCommand, BW_EVENT_MEDIA_SEEK);
    }
}
void bw_media_video(const char *title, double duration, int32_t previous, int32_t next) {
    if (!targets) return;
    @autoreleasepool {
        [info removeAllObjects];
        info[MPMediaItemPropertyTitle] = [NSString stringWithUTF8String:title] ?: @"Video";
        info[MPNowPlayingInfoPropertyMediaType] = @(MPNowPlayingInfoMediaTypeVideo);
        BOOL known = isfinite(duration) && duration > 0;
        if (known) info[MPMediaItemPropertyPlaybackDuration] = @(duration);
        MPRemoteCommandCenter *center = MPRemoteCommandCenter.sharedCommandCenter;
        center.previousTrackCommand.enabled = previous != 0;
        center.nextTrackCommand.enabled = next != 0;
        center.changePlaybackPositionCommand.enabled = known;
    }
}
void bw_media_state(double position, double rate, int32_t playing) {
    if (!targets) return;
    @autoreleasepool {
        info[MPNowPlayingInfoPropertyElapsedPlaybackTime] = @(position);
        info[MPNowPlayingInfoPropertyPlaybackRate] = @(rate);
        info[MPNowPlayingInfoPropertyDefaultPlaybackRate] = @1.0;
        MPNowPlayingInfoCenter *center = MPNowPlayingInfoCenter.defaultCenter;
        center.nowPlayingInfo = info;
        center.playbackState = playing ? MPNowPlayingPlaybackStatePlaying : MPNowPlayingPlaybackStatePaused;
    }
}
BWEvent bw_media_poll(void) {
    if (!count) return (BWEvent){0};
    BWEvent event = queue[first];
    first = (first + 1) % QUEUE; --count;
    return event;
}
void bw_media_close(void) {
    if (!targets) return;
    @autoreleasepool {
        for (NSArray *entry in targets) [(MPRemoteCommand *)entry[0] removeTarget:entry[1]];
        targets = nil; info = nil; count = 0;
        MPNowPlayingInfoCenter *center = MPNowPlayingInfoCenter.defaultCenter;
        center.playbackState = MPNowPlayingPlaybackStateStopped;
        center.nowPlayingInfo = nil;
    }
}
