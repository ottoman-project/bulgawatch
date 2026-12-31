#!/usr/bin/env python3
"""Compare the time of each audio decoder with FFmpeg's, on one thread."""
import argparse
from pathlib import Path
import statistics
import subprocess
import tempfile

SOURCE = 'anoisesrc=color=pink:amplitude=0.25:r={rate}:d={seconds}:seed={seed}[n{seed}];sine=f={tone}:r={rate}:d={seconds}[s{seed}];[n{seed}][s{seed}]amix=2[c{seed}]'
CASES = (
    ('FLAC 16-bit stereo', 'flac', 'flac', 2, 'stereo', ['-c:a', 'flac', '-sample_fmt', 's16']),
    ('FLAC 24-bit stereo', 'flac', 'flac', 2, 'stereo', ['-c:a', 'flac', '-sample_fmt', 's32', '-bits_per_raw_sample', '24']),
    ('FLAC 16-bit 5.1', 'flac', 'flac', 6, '5.1', ['-c:a', 'flac', '-sample_fmt', 's16']),
    ('ALAC 16-bit stereo', 'm4a', 'alac', 2, 'stereo', ['-c:a', 'alac', '-sample_fmt', 's16p']),
    ('ALAC 24-bit stereo', 'm4a', 'alac', 2, 'stereo', ['-c:a', 'alac', '-sample_fmt', 's32p']),
    ('Layer II stereo', 'mp2', 'mp2float', 2, 'stereo', ['-c:a', 'mp2', '-b:a', '256k']),
    ('AC-3 stereo', 'ac3', 'ac3', 2, 'stereo', ['-c:a', 'ac3', '-b:a', '192k']),
    ('AC-3 5.1', 'ac3', 'ac3', 6, '5.1(side)', ['-c:a', 'ac3', '-b:a', '448k']),
    ('E-AC-3 5.1', 'eac3', 'eac3', 6, '5.1(side)', ['-c:a', 'eac3', '-b:a', '384k']),
    ('AAC-LC stereo', 'm4a', 'aac', 2, 'stereo', ['-c:a', 'aac', '-b:a', '192k']),
    ('AAC-LC 5.1', 'm4a', 'aac', 6, '5.1', ['-c:a', 'aac', '-b:a', '448k']),
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', default='ffmpeg')
    parser.add_argument('--native', required=True, type=Path, help='audio_reader built at -O2')
    parser.add_argument('--reference', required=True, type=Path, help='audio_time_reference')
    parser.add_argument('--runs', type=int, default=7)
    parser.add_argument('--seconds', type=int, default=60)
    parser.add_argument('files', nargs='*', type=Path, help='further files to measure')
    args = parser.parse_args()

    def measure(command):
        fields = subprocess.run([str(x) for x in command], check=True, capture_output=True, text=True).stdout.split()
        return int(fields[0])/int(fields[2]), float(fields[3])

    with tempfile.TemporaryDirectory() as folder:
        cases = []
        for i, (name, suffix, decoder, channels, layout, options) in enumerate(CASES):
            path = Path(folder)/f'{i}.{suffix}'
            graph = ';'.join(SOURCE.format(rate=48000, seconds=args.seconds, seed=c, tone=220*(c+1)) for c in range(channels))
            graph += ';'+''.join(f'[c{c}]' for c in range(channels))+f'join=inputs={channels}:channel_layout={layout}[o]'
            subprocess.run([args.ffmpeg, '-nostdin', '-v', 'error', '-filter_complex', graph, '-map', '[o]', *options, str(path)], check=True)
            cases.append((name, path, [decoder]))
        cases += [(path.name, path, []) for path in args.files]
        print(f'{"":24}{"Bulga":>12}{"FFmpeg":>12}{"ratio":>8}   ms per minute of sound')
        for name, path, decoder in cases:
            ours, theirs = [], []
            for _ in range(args.runs):
                for times, command in ((ours, [args.native, '--time', path]), (theirs, [args.reference, path, *decoder])):
                    length, seconds = measure(command)
                    times.append(seconds*1000*60/length)
            a, b = statistics.median(ours), statistics.median(theirs)
            print(f'{name:24}{a:12.1f}{b:12.1f}{a/b:8.2f}')


if __name__ == '__main__':
    main()
