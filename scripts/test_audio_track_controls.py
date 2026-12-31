#!/usr/bin/env python3
"""Exercise A-key switching through the real video/audio player loop."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
from test_audio_tracks import fixture, run


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--ffmpeg',required=True); p.add_argument('--player',required=True)
    args=p.parse_args(); base={k:v for k,v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    with tempfile.TemporaryDirectory(prefix='bulga-track-controls-') as directory:
        root=Path(directory); clip=fixture(args.ffmpeg,root)
        single=root/'single.mkv'; silent=root/'silent.mkv'
        run([args.ffmpeg,'-v','error','-i',clip,'-map','0:v','-map','0:1','-c','copy',single])
        run([args.ffmpeg,'-v','error','-i',clip,'-map','0:v','-c','copy',silent])
        for mode in ('playing','paused','disabled','video-only','single','silent','auto'):
            options=[]; media=single if mode=='single' else silent if mode=='silent' else clip
            if mode=='video-only': options=['--video-only']
            elif mode!='silent': options=['--aid','auto' if mode=='auto' else '1']
            if mode=='disabled': options+=['--osd','no']
            trace=root/'trace.txt'; pcm=root/'pcm.f32'
            env=dict(base,BULGAWATCH_TEST_AUDIO_TRACKS=mode,BULGAWATCH_TEST_TRACK_TRACE=str(trace),BULGAWATCH_TEST_PCM=str(pcm))
            r=run([args.player,'--stats',*options,media],env=env)
            stats={}
            for line in r.stderr.decode().splitlines():
                if line.startswith('[stats] kind=final '): stats.update(p.split('=',1) for p in line.split() if '=' in p)
            assert stats['seeks']=='0' and stats['rate_changes']=='2' and stats['video_generation']=='0',stats
            assert stats['paused']==str(mode!='playing').lower(),stats
            expected=0 if mode in ('video-only','single','silent') else 3
            assert int(stats['track_revision'])==expected and stats['track_error']=='0',stats
            assert stats['stream']==('-1' if mode in ('video-only','silent') else '2' if mode=='auto' else '1'),stats
            if mode not in ('video-only','silent'):
                assert abs(float(stats['speed'])-1.1)<1e-8,stats
                gains=[float(dict(p.split('=') for p in line.split())['gain']) for line in trace.read_text().splitlines()]
                if expected: assert any(abs(g)<1e-6 for g in gains),gains
                assert float(stats['av_abs_max_ms'])<150,stats
            marker=next(line for line in r.stdout.decode().splitlines() if line.startswith('audio-track-controls '))
            print('PASS',marker)


if __name__=='__main__': main()
