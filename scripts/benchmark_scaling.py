#!/usr/bin/env python3
"""Compare the speed of the CPU scaler with libswscale.

Both programs scale one picture many times and report each run. They take
turns, and the first runs of each turn only warm the caches. swscale runs with
accurate rounding and full chroma interpolation, which is what Bulga does.
Build the reference first with yugoc build --release swscale_reference.
"""
import argparse
import os
from pathlib import Path
import random
import statistics
import subprocess
import tempfile

UHD, HD = (3840, 2160), (1920, 1080)
CASES = {
    'down8': ('yuv420p', UHD, 'yuv420p', HD, 'bicubic'), 'up8': ('yuv420p', HD, 'yuv420p', UHD, 'bicubic'),
    'down10': ('yuv420p10le', UHD, 'yuv420p10le', HD, 'bicubic'), 'up10': ('yuv420p10le', HD, 'yuv420p10le', UHD, 'bicubic'),
    'bgra': ('yuv420p', UHD, 'bgra', UHD, 'bicubic'),
    'bilinear': ('yuv420p', UHD, 'yuv420p', HD, 'bilinear'), 'lanczos': ('yuv420p', UHD, 'yuv420p', (1280, 720), 'lanczos'),
    'bgra-down': ('yuv420p', UHD, 'bgra', HD, 'bicubic'), 'rgb-in': ('bgra', UHD, 'yuv420p', UHD, 'bicubic'),
    'nv12': ('yuv420p', UHD, 'nv12', UHD, 'bicubic'), 'from-nv12': ('nv12', UHD, 'yuv420p', UHD, 'bicubic'),
    'p010': ('yuv420p10le', UHD, 'p010le', UHD, 'bicubic'), 'depth': ('yuv420p10le', UHD, 'yuv420p', UHD, 'bicubic'),
    'yuyv': ('yuyv422', UHD, 'yuv420p', HD, 'bicubic')}


def frame(name, size):
    w, h = size
    deep = '10' in name or '16' in name
    n = {'yuv420p': w*h*3//2, 'nv12': w*h*3//2, 'yuv420p10le': w*h*3//2, 'yuyv422': 2*w*h, 'bgra': 4*w*h}[name]
    noise = random.Random(1).randbytes(1 << 20)
    data = (noise*(n*(2 if deep else 1)//len(noise)+1))[:n*(2 if deep else 1)]
    if deep:
        data = bytearray(data)
        data[1::2] = data[1::2].translate(bytes(i & 3 for i in range(256)))
    return bytes(data)


def times(command, skip):
    out = subprocess.run(list(map(str, command)), check=True, capture_output=True, text=True).stdout.split()
    return [int(v)/1e6 for v in out[skip:]]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--native', required=True, help='scale_video_O2')
    parser.add_argument('--reference', help='swscale_reference')
    parser.add_argument('--baseline', help='scale_video_O2 of an earlier build')
    parser.add_argument('--threads', type=int, choices=range(1, 9), action='append')
    parser.add_argument('--turns', type=int, default=3)
    parser.add_argument('--runs', type=int, default=12)
    parser.add_argument('case', nargs='*', help=f'any of {", ".join(CASES)}')
    args = parser.parse_args()
    print('Load average before:', *(f'{v:.1f}' for v in os.getloadavg()))
    print('| Case | Threads | Program | Median ms | Best ms |')
    print('| --- | ---: | --- | ---: | ---: |')
    with tempfile.TemporaryDirectory() as folder:
        for case in args.case or CASES:
            source, size, target, new, name = CASES[case]
            data = Path(folder)/f'{source}-{size[0]}'
            if not data.exists():
                data.write_bytes(frame(source, size))
            for threads in args.threads or (1, 4):
                native = ['--raw', source, 'x'.join(map(str, size)), '--from', '1:1:1:0:1', '--size', 'x'.join(map(str, new)), '--format', target,
                          '--filter', name, '--threads', threads, '--benchmark', args.runs, data, '-']
                programs = {'Bulga': [args.native, *native]}
                if args.reference:
                    programs['swscale'] = [args.reference, source, *size, target, *new, name, threads, args.runs, data, '/dev/null']
                if args.baseline:
                    programs['Baseline'] = [args.baseline, *native]
                results = {p: [] for p in programs}
                names = list(programs)
                for turn in range(args.turns):
                    for p in names[turn % len(names):]+names[:turn % len(names)]:
                        results[p] += times(programs[p], min(2, args.runs-1))
                for p, values in results.items():
                    print(f'| {case} | {threads} | {p} | {statistics.median(values):.2f} | {min(values):.2f} |', flush=True)
    print('Load average after:', *(f'{v:.1f}' for v in os.getloadavg()))


if __name__ == '__main__':
    main()
