#!/usr/bin/env python3
"""Compare AV1 decoding speed, CPU work and memory with dav1d.

Both decoders run as whole processes on the same IVF file, in rotated order,
without writing pixels. Wall time for Bulga excludes process start. The clip
must be long enough (100 frames or more) for that to be negligible.
"""
import argparse
import re
import shutil
import statistics
import subprocess
import tempfile
import time


def measure(command):
    with tempfile.TemporaryFile('w+') as report:
        start = time.perf_counter()
        result = subprocess.run(['/usr/bin/time', '-l', *command], stdout=subprocess.PIPE, stderr=report, text=True, check=True)
        elapsed = time.perf_counter()-start
        report.seek(0)
        text = report.read()
    def counter(name):
        match = re.search(rf'(\d+)\s+{name}', text)
        return int(match[1]) if match else 0
    return [elapsed, counter('cycles elapsed'), counter('instructions retired'), counter('peak memory footprint'), result.stdout]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--native', required=True, help='av1_decode_O2')
    parser.add_argument('--baseline', help='av1_decode_O2 of an earlier build')
    parser.add_argument('--dav1d', default=shutil.which('dav1d'))
    parser.add_argument('--threads', type=int, choices=(1, 4, 6), action='append')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('clip', nargs='+')
    args = parser.parse_args()
    if not args.dav1d:
        parser.error('dav1d not found; pass --dav1d')
    lanes = {1: ['--serial'], 4: ['--four-lanes'], 6: []}
    print('| Clip | Threads | Decoder | Median fps | Best fps | M cycles/frame | M instructions/frame | Peak MiB |')
    print('| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |')
    for clip in args.clip:
        for threads in args.threads or (1, 4, 6):
            commands = {'Bulga': [args.native, '--benchmark', *lanes[threads], clip],
                        'dav1d': [args.dav1d, '-q', '--threads', str(threads), '-i', clip, '-o', '/dev/null', '--muxer', 'null']}
            if args.baseline:
                commands['Baseline'] = [args.baseline, *commands['Bulga'][1:]]
            names = list(commands)
            runs = {name: [] for name in names}
            frames = 0
            for turn in range(args.runs+1):
                for name in names[turn % len(names):]+names[:turn % len(names)]:
                    run = measure(commands[name])
                    if name != 'dav1d':
                        frames, nanoseconds = map(int, run[4].split())
                        run[0] = nanoseconds/1e9
                    if turn:
                        runs[name].append(run)
            for name in names:
                seconds, cycles, instructions, peak = ([r[i] for r in runs[name]] for i in range(4))
                print(f'| {clip.rsplit("/", 1)[-1]} | {threads} | {name} | {frames/statistics.median(seconds):.1f} | {frames/min(seconds):.1f} '
                      f'| {statistics.median(cycles)/frames/1e6:.0f} | {statistics.median(instructions)/frames/1e6:.0f} | {max(peak)/2**20:.0f} |', flush=True)


if __name__ == '__main__':
    main()
