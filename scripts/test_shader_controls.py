#!/usr/bin/env python3
"""Real player/decoder loop: shader commands, asynchronous completion and OSD."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run(command, **kwargs):
    result = subprocess.run(list(map(str, command)), capture_output=True, text=True, timeout=20, **kwargs)
    assert result.returncode == 0, (command, result.returncode, result.stdout, result.stderr)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    assert 'Shift+H' in run([args.player, '--help']).stdout
    with tempfile.TemporaryDirectory(prefix='bulga-shader-controls-') as directory:
        clip = Path(directory) / 'clip.mkv'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=8',
             '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=8', '-c:v', 'ffv1', '-c:a', 'pcm_s16le', clip])
        for mode in ('playing', 'paused', 'disabled', 'no-shaders', 'pending-quit'):
            for audio in (True, False):
                options = [] if audio else ['--video-only']
                if mode != 'no-shaders': options += ['--shader', 'test-package']
                if mode == 'disabled': options += ['--osd', 'no']
                result = run([args.player, '--stats', *options, clip], env=dict(env, BULGAWATCH_TEST_SHADER_CONTROLS=mode))
                stats = {}
                for line in result.stderr.splitlines():
                    if line.startswith('[stats] ') and 'kind=final ' in line:
                        stats.update(part.split('=', 1) for part in line.split() if '=' in part)
                assert stats and stats['seeks'] == '0' and stats['rate_changes'] == '0', result.stderr
                assert stats['paused'] == str(mode == 'no-shaders').lower(), stats
                marker = next(line for line in result.stdout.splitlines() if line.startswith('shader-controls '))
                print('PASS', 'A/V' if audio else 'video-only', marker)


if __name__ == '__main__':
    main()
