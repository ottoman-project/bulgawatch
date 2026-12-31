#!/usr/bin/env python3
"""Stop and reopen a six-minute video with the real player loop and a fake window."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    parser.add_argument('--probe', action='append', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-resume-') as directory:
        root = Path(directory)
        state = root / 'state'
        env['BULGAWATCH_STATE_DIR'] = str(state)

        def run(command, expected=0, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=30,
                                    env=dict(env, **extra))
            assert result.returncode == expected, (command, result.returncode, result.stdout, result.stderr)
            return result

        def play(actions, *options, expected=0):
            result = run([args.player, '--stats', *options], expected, BULGAWATCH_TEST_RESUME=actions)
            rows = [row for row in result.stderr.splitlines() if 'kind=final ' in row]
            stats = dict(part.split('=', 1) for row in rows for part in row.split() if '=' in part)
            return result, stats

        def entry():
            files = list((state / 'resume').iterdir()) if (state / 'resume').exists() else []
            if not files:
                return None
            assert len(files) == 1 and files[0].stat().st_mode & 0o777 == 0o600, files
            lines = files[0].read_text().splitlines()
            assert lines[0] == 'bulgawatch-resume 1' and lines[-1] == 'end', lines
            return {key: int(value) for key, value in (line.split() for line in lines[1:-1])}

        for i, probe in enumerate(args.probe):
            files = [root / name for name in ('first', 'moved', 'other')]
            files[0].write_bytes(os.urandom(200000))
            shutil.copy(files[0], files[1])
            files[2].write_bytes(os.urandom(200000))
            run([probe, *files], BULGAWATCH_STATE_DIR=str(root / f'probe{i}'))
        for options in (['--resume'], ['--resume', 'maybe'], ['--resume', 'no', '--resume', 'no'],
                        ['--probe', '--resume', 'no'], ['--audio-only', '--resume', 'yes']):
            run([args.player, *options, 'unused.mkv'], 2)
        assert '--resume yes|no' in run([args.player, '--help']).stdout

        captions, clip, short = root / 'captions.srt', root / 'clip.mkv', root / 'short.mkv'
        captions.write_text('1\n00:00:01,000 --> 00:05:50,000\nHello\n')
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=8:duration=360',
             '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=360', '-i', captions,
             '-map', '0', '-map', '1', '-map', '1', '-map', '2', '-c:v', 'libx264', '-preset', 'ultrafast',
             '-g', '16', '-c:a', 'aac', '-b:a', '48k', '-c:s', 'srt', clip])
        run([args.ffmpeg, '-v', 'error', '-i', clip, '-t', '20', '-map', '0:v', '-c', 'copy', short])
        minute = 'f' * 14

        play('', short)
        play(minute, '--resume', 'no', clip)
        assert not state.exists() or {file.name for file in state.iterdir()} == {'recent'}
        assert entry() is None
        play('ff', clip)
        assert entry() is None

        play(minute, clip)
        first = entry()
        assert 68000 <= first['position-ms'] <= 80000 and abs(first['duration-ms'] - 360000) < 500, first
        clip = clip.rename(root / 'renamed.mkv')
        _, stats = play('', clip)
        assert stats['seeks'] == '1' and int(stats['seek_failed']) == 0, stats
        second = entry()
        assert first['position-ms'] - 300 <= second['position-ms'] <= first['position-ms'] + 5000, (first, second)
        _, stats = play('', '--video-only', clip)
        assert stats['seeks'] == '1' and entry()['audio'] == second['audio'], (stats, entry())
        _, stats = play('', '--resume', 'no', clip)
        assert stats['seeks'] == '0' and entry()['position-ms'] >= first['position-ms'] - 300
        _, stats = play('r', clip)
        assert stats['seeks'] == '2' and entry() is None, (stats, entry())
        print('PASS stop, move, continue, ignore and start over')

        play(minute + 'pwk', clip, expected=9)
        assert entry()['position-ms'] >= 68000
        print('PASS crash after pausing')

        play('awxvw', '--sid', '3', clip)
        saved = entry()
        assert (saved['audio'], saved['subtitle'], saved['subtitle-delay-ms'], saved['subtitle-visible']) == (2, 3, 100, 0), saved
        play('', clip)
        assert {k: v for k, v in entry().items() if k != 'position-ms'} == \
               {k: v for k, v in saved.items() if k != 'position-ms'}, (saved, entry())
        play('', '--aid', '1', '--sid', 'no', clip)
        assert (entry()['audio'], entry()['subtitle']) == (1, -2), entry()
        print('PASS tracks and command-line precedence')

        file = next((state / 'resume').iterdir())
        text = file.read_text()
        file.write_text(text[:len(text) // 2])
        _, stats = play('', clip)
        assert stats['seeks'] == '0', stats
        file.write_text('\n'.join('position-ms 335000' if row.startswith('position') else row
                                  for row in text.split('\n')))
        _, stats = play('ffff', clip)
        assert stats['seeks'] == '5' and entry() is None, (stats, entry())
        print('PASS damaged and finished entries')


if __name__ == '__main__':
    main()
