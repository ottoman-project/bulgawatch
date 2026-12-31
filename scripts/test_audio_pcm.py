#!/usr/bin/env python3
"""Compare queued worker samples with CLI format conversion plus standalone native DSP."""
import argparse
import array
import math
import os
from pathlib import Path
import subprocess
import tempfile


def run(command, **kwargs):
    return subprocess.run([str(x) for x in command], capture_output=True, check=True, timeout=30, **kwargs)


def compare(ffmpeg, binary, processor, media, root, time_base=None, engine='auto'):
    environment = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    for rate in (44100, 48000):
        for speed, pitch in ((1, 'yes'), (1.25, 'yes'), (1.25, 'no')):
            filters = [f'aresample=osr={rate}:first_pts=0:async=1:min_hard_comp=0.001',
                       f'aformat=sample_fmts=flt:sample_rates={rate}:channel_layouts=stereo', 'asetpts=N/SR/TB']
            if time_base:
                # Match the decoder's container time base; the CLI otherwise
                # rounds Matroska timestamps into sample ticks before filtering.
                filters.insert(0, f'asettb={time_base}')
            converted = run([ffmpeg, '-v', 'error', '-i', media, '-vn', '-af', ','.join(filters), '-f', 'f32le', '-']).stdout
            expected = array.array('f', run([processor, rate, speed, 137, pitch], input=converted).stdout)
            capture = root / f'pcm-{rate}-{speed}-{pitch}.f32'
            result = run([binary, '--audio-only', '--media-engine', engine, '--stats',
                          '--speed', speed, '--pitch-correction', pitch, media],
                         env=dict(environment, BULGAWATCH_TEST_PCM=str(capture), BULGAWATCH_TEST_AUDIO_RATE=str(rate)))
            actual = array.array('f', capture.read_bytes())
            assert len(actual) == len(expected), (rate, speed, pitch, len(actual), len(expected))
            assert actual and all(math.isfinite(x) for x in actual)
            error = max(abs(a-b) for a,b in zip(actual, expected))
            assert error < 1e-5, (rate, speed, pitch, 'peak error', error)
            log = result.stderr.decode()
            assert f' rate={rate} ' in log, log
            print(f'PASS {Path(binary).parent.name}: {rate} Hz, {speed}x pitch={pitch}, '
                  f'{media.name}, {len(actual)//2} frames, sample error={error:.8g}, peak={max(map(abs,actual)):.5f}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--binary', required=True)
    parser.add_argument('--processor', required=True)
    parser.add_argument('--file', type=Path, help='optional short local audio clip; no copyrighted fixture is stored in the repository')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bulgawatch-pcm-') as directory:
        root = Path(directory)
        media = args.file.resolve() if args.file else root / 'audio.m4a'
        if not args.file:
            run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i',
                 'aevalsrc=0.2*sin(2*PI*997*t)+0.1*sin(2*PI*81*t)|0.2*sin(2*PI*733*t):s=44100:d=1.5',
                 '-c:a', 'aac', media])
        # FFmpeg keeps AAC end padding that the native decoder trims.
        compare(args.ffmpeg, Path(args.binary).resolve(), Path(args.processor).resolve(), media, root, engine='provider')
        if not args.file:
            gap = root / 'gap.mkv'
            run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i',
                 'sine=frequency=997:sample_rate=44100:duration=1.5', '-af',
                 "aselect='not(between(t,0.5,0.75))'", '-c:a', 'pcm_s16le', gap])
            compare(args.ffmpeg, Path(args.binary).resolve(), Path(args.processor).resolve(), gap, root, time_base='1/1000')


if __name__ == '__main__':
    main()
