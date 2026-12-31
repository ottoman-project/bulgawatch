#!/usr/bin/env python3
"""Compare H.266 decoding speed, CPU work and memory with vvdec.

Both decoders run as whole processes on the same raw stream, in rotated order,
without writing pixels. Compare small differences by cycles, which vary less
with the load of the machine than time does.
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
    parser.add_argument('--native', required=True, help='vvc_decode_O2')
    parser.add_argument('--baseline', help='vvc_decode_O2 of an earlier build')
    parser.add_argument('--vvdec', default=shutil.which('vvdecapp') or 'build/vvc-tools/bin/vvdecapp')
    parser.add_argument('--threads', type=int, choices=(1, 4, 6), action='append')
    parser.add_argument('--runs', type=int, default=5)
    parser.add_argument('clip', nargs='+')
    args = parser.parse_args()
    print('| Clip | Threads | Decoder | Median fps | Best fps | M cycles/frame | M instructions/frame | Peak MiB |')
    print('| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |')
    for clip in args.clip:
        for threads in args.threads or (1, 4, 6):
            commands = {'Bulga': [args.native, '--benchmark', '--threads', str(threads), clip],
                        'vvdec': [args.vvdec, '-v', '3', '-t', str(threads), '-b', clip]}
            if args.baseline:
                commands['Baseline'] = [args.baseline, *commands['Bulga'][1:]]
            names = list(commands)
            runs = {name: [] for name in names}
            frames = 0
            for turn in range(args.runs+1):
                for name in names[turn % len(names):]+names[:turn % len(names)]:
                    run = measure(commands[name])
                    if name == 'vvdec':
                        frames = int(re.search(r'(\d+) frames decoded', run[4])[1])
                    if turn:
                        runs[name].append(run)
            for name in names:
                seconds, cycles, instructions, peak = ([r[i] for r in runs[name]] for i in range(4))
                print(f'| {clip.rsplit("/", 1)[-1]} | {threads} | {name} | {frames/statistics.median(seconds):.1f} | {frames/min(seconds):.1f} '
                      f'| {statistics.median(cycles)/frames/1e6:.0f} | {statistics.median(instructions)/frames/1e6:.0f} | {max(peak)/2**20:.0f} |', flush=True)


if __name__ == '__main__':
    main()
