#!/usr/bin/env python3
"""Keep the real Yugo playback loop responsive while a two-slot fake GPU stalls."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile
from test_diagnostics import fields, reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    player = Path(args.player).resolve()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    with tempfile.TemporaryDirectory(prefix='bulga-async-gpu-') as tmp:
        clip, short = Path(tmp) / 'clip.mkv', Path(tmp) / 'short.mkv'
        for path, duration in ((clip, 12), (short, .25)):
            subprocess.run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', f'testsrc2=size=320x180:rate=24:duration={duration}',
                            '-f', 'lavfi', '-i', f'sine=sample_rate=48000:duration={duration}', '-c:v', 'libx264', '-pix_fmt', 'yuv420p',
                            '-c:a', 'pcm_s16le', str(path)], check=True, timeout=30)
        for scenario in ('quit', 'paused', 'seek', 'resize', 'controls', 'eof', 'error-paused', 'quiet'):
            options = ['--osd', 'no'] if scenario == 'quiet' else ['--stats']
            result = subprocess.run([str(player), *options, str(short if scenario == 'eof' else clip)],
                                    env=dict(env, BULGAWATCH_TEST_GPU=scenario), capture_output=True, text=True, timeout=15)
            assert result.returncode == (1 if scenario == 'error-paused' else 0), (scenario, result.stdout, result.stderr)
            lines = [fields(line) for line in result.stdout.splitlines() if line.startswith('async-window ')]
            assert len(lines) == 1, result.stdout
            row = lines[0]
            assert row['peak'] == '2' and int(row['phase']) >= 1, row
            assert float(row['gap_ms']) < 250 and float(row['quit_ms']) < 750, row
            if scenario == 'quit':
                assert int(row['pending']) == 2 and row['quit_ms'] != '0.000', row
            elif scenario == 'error-paused':
                assert int(row['failed']) >= 1, row
            else:
                assert int(row['completed']) >= 6 and row['pending'] == '0', row
            if scenario in ('seek', 'resize', 'controls'):
                assert int(row['stale']) >= 2, row
            if scenario != 'quiet':
                stats, _ = reports(result)
                assert stats['wait_samples'] == '0' and stats['rebuffer_events'] == '0', stats
                if scenario == 'controls':
                    assert stats['seeks'] == '1' and stats['rate_changes'] == '2', stats
                if scenario == 'eof':
                    assert stats['video_ended'] == 'true', stats
            else:
                assert '[stats]' not in result.stderr
            print(f'PASS GPU stall: {scenario}; poll gap {row["gap_ms"]} ms')


if __name__ == '__main__':
    main()
