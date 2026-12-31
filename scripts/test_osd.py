#!/usr/bin/env python3
"""Real player loop with structured pointer events and independent surface counters."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run(command, expected=0, **kwargs):
    result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=20, **kwargs)
    assert result.returncode == expected, (command, result.returncode, result.stdout, result.stderr)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    player = Path(args.player).resolve()
    for options in (['--osd'], ['--osd', 'maybe'], ['--osd', 'yes', '--osd', 'no'],
                    ['--audio-only', '--osd', 'no'], ['--probe', '--osd', 'yes'], ['--list-tracks', '--osd', 'no']):
        run([player, *options, 'unused.mkv'], expected=2)
    assert '--osd yes|no' in run([player, '--help']).stdout
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-osd-') as directory:
        root = Path(directory)
        clip, short = root / 'clip.mkv', root / 'short.mkv'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=8',
             '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=8', '-c:v', 'libx264', '-g', '24',
             '-bf', '3', '-c:a', 'pcm_s16le', clip])
        run([args.ffmpeg, '-v', 'error', '-i', clip, '-t', '1', '-c', 'copy', short])
        for mode in ('live', 'paused', 'cancel', 'resize', 'hidden', 'idle', 'disabled', 'eof', 'leave', 'messages', 'messages-disabled', 'buttons'):
            for audio in (True, False) if mode in ('live', 'paused', 'cancel', 'resize', 'leave', 'messages', 'messages-disabled') else (True,):
                options = [] if audio else ['--video-only']
                if mode in ('disabled', 'messages-disabled'):
                    options += ['--osd', 'no']
                result = run([player, '--stats', *options, short if mode == 'eof' else clip],
                             env=dict(env, BULGAWATCH_TEST_OSD=mode))
                stats = {}
                for row in result.stderr.splitlines():
                    if row.startswith('[stats] ') and 'kind=final ' in row:
                        stats.update(part.split('=', 1) for part in row.split() if '=' in part)
                assert stats, result.stderr
                seeks = int(stats['seeks'])
                line = next(row for row in result.stdout.splitlines() if row.startswith('osd-window '))
                # A drag seeks again every 100 ms, which can pass here on a busy computer.
                again = float(line.split('drag_ms=')[1]) >= 100
                if mode in ('live', 'paused'): assert 2 <= seeks <= 3, stats
                elif mode in ('cancel', 'resize', 'leave'): assert 1 <= seeks <= 1 + again, (line, stats)
                elif mode == 'eof': assert seeks == 1, stats
                else: assert seeks == 0, stats
                assert stats['paused'] == str(mode in ('paused', 'idle', 'hidden', 'messages', 'messages-disabled')).lower(), stats
                assert int(stats['seek_failed']) == 0, stats
                if mode.startswith('messages'):
                    assert int(stats['rate_changes']) == 2, stats
                    if audio: assert stats['speed'] == '1.1', stats
                if mode == 'buttons':
                    assert int(stats['rate_changes']) == 1 and stats['speed'] == '1.25', stats
                changes = 2 if mode.startswith('messages') else 1 if mode == 'buttons' else 0
                if audio: assert int(stats['generation']) == seeks + changes, stats
                print('PASS', 'A/V' if audio else 'video-only', line)


if __name__ == '__main__':
    main()
