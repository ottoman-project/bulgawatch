#include "../native/now_playing.m"
#include <assert.h>
#include <stdio.h>

int main(void) {
    @autoreleasepool {
        MPRemoteCommandCenter *commands = MPRemoteCommandCenter.sharedCommandCenter;
        MPNowPlayingInfoCenter *center = MPNowPlayingInfoCenter.defaultCenter;
        bw_media_state(1, 1, 1); bw_media_video("early", 1, 0, 0); bw_media_close();
        assert(!center.nowPlayingInfo && bw_media_poll().kind == 0);
        for (int round = 0; round < 2; ++round) {
            bw_media_open(); bw_media_open();
            assert(targets.count == 6);
            bw_media_video("Фильм é", 120, 0, 1);
            bw_media_state(30, 1.5, 1);
            NSDictionary *shown = center.nowPlayingInfo;
            assert([shown[MPMediaItemPropertyTitle] isEqual:@"Фильм é"]);
            assert([shown[MPMediaItemPropertyPlaybackDuration] doubleValue] == 120);
            assert([shown[MPNowPlayingInfoPropertyElapsedPlaybackTime] doubleValue] == 30);
            assert([shown[MPNowPlayingInfoPropertyPlaybackRate] doubleValue] == 1.5);
            assert(center.playbackState == MPNowPlayingPlaybackStatePlaying);
            assert(!commands.previousTrackCommand.enabled && commands.nextTrackCommand.enabled);
            assert(commands.changePlaybackPositionCommand.enabled);
            bw_media_video("\xff\xfe", 0, 1, 0);
            bw_media_state(0, 0, 0);
            shown = center.nowPlayingInfo;
            assert(shown[MPMediaItemPropertyTitle] && !shown[MPMediaItemPropertyPlaybackDuration]);
            assert(center.playbackState == MPNowPlayingPlaybackStatePaused);
            assert(commands.previousTrackCommand.enabled && !commands.nextTrackCommand.enabled);
            assert(!commands.changePlaybackPositionCommand.enabled);
            for (int i = 0; i < QUEUE; ++i) assert(push(i + 1, i) == MPRemoteCommandHandlerStatusSuccess);
            assert(push(99, 0) == MPRemoteCommandHandlerStatusCommandFailed);
            for (int i = 0; i < QUEUE; ++i) { BWEvent e = bw_media_poll(); assert(e.kind == i + 1 && e.x == i); }
            assert(bw_media_poll().kind == 0);
            push(1, 0);
            bw_media_close(); bw_media_close();
            assert(!targets && bw_media_poll().kind == 0);
            assert(push(1, 0) == MPRemoteCommandHandlerStatusCommandFailed);
            assert(center.playbackState == MPNowPlayingPlaybackStateStopped);
        }
        puts("now playing bridge passed");
    }
    return 0;
}
