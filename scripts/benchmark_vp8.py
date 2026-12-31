#!/usr/bin/env python3
"""Compare VP8/VP9 frame decode time with libvpx, a prior native build, or both."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile


def run(command):
    with tempfile.TemporaryFile() as output:
        child = subprocess.Popen(command, stdout=output)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, command)
        output.seek(0)
        records = [line.split() for line in output]
    order = [(int(pts), shown) for pts, shown, _ in records]
    times = [int(ns) for _, _, ns in records]
    if not times or min(times) <= 0:
        raise ValueError("missing packet timing")
    visible = []
    elapsed = 0
    for (_, shown), duration in zip(order, times):
        elapsed += duration
        if shown == b'true':
            visible.append(elapsed)
            elapsed = 0

    def p95_ms(samples):
        return sorted(samples)[math.ceil(.95*len(samples))-1] / 1e6

    metrics = dict(visible_fps=len(visible) * 1e9 / sum(times),
                   p95_packet_ms=p95_ms(times), cpu_s=usage.ru_utime + usage.ru_stime,
                   peak_rss_mib=usage.ru_maxrss / (1048576 if sys.platform == 'darwin' else 1024))
    if visible:
        metrics['p95_visible_decode_ms'] = p95_ms(visible)
    return order, metrics


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--native', required=True)
    p.add_argument('--libvpx', help='vp8_libvpx timing probe')
    p.add_argument('--libvpx-row-mt', action='store_true', help='also time libvpx with VP9 row multithreading enabled')
    p.add_argument('--baseline', help='native timing probe from the baseline revision')
    p.add_argument('--threads', type=int, choices=(1, 2, 4), default=1)
    p.add_argument('--runs', type=int, default=5, help='measured runs per decoder after one warmup (default: 5)')
    p.add_argument('ivf', nargs='+', type=Path)
    args = p.parse_args()
    if args.runs < 1:
        p.error('--runs must be positive')
    if not (args.baseline or args.libvpx):
        p.error('provide --baseline, --libvpx, or both')
    if args.libvpx_row_mt and not args.libvpx:
        p.error('--libvpx-row-mt requires --libvpx')
    for path in args.ivf:
        with path.open('rb') as source:
            codec = source.read(12)[8:12]
        if args.threads > 1 and args.threads != (4 if codec == b'VP90' else 2):
            p.error('native parallel mode uses four threads for VP9 and two for VP8')
        mode = '--benchmark-serial' if args.threads == 1 else '--benchmark'
        commands = {'native': [args.native, mode, str(path)]}
        if args.baseline:
            commands['baseline'] = [args.baseline, mode, str(path)]
        if args.libvpx:
            commands['libvpx'] = [args.libvpx, str(args.threads), str(path)]
        if args.libvpx_row_mt:
            if codec != b'VP90':
                p.error('--libvpx-row-mt requires VP9 input')
            commands['libvpx_row_mt'] = [*commands['libvpx'], '--row-mt']
        runs = {name: [] for name in commands}
        expected = None
        names = list(commands)
        for repeat in range(args.runs+1):
            first = repeat % len(names)
            for name in names[first:] + names[:first]:
                order, measurements = run(commands[name])
                if expected is None:
                    expected = order
                if order != expected:
                    raise ValueError(f'display flags or packet timestamps differ on {path}')
                if repeat:
                    runs[name].append(measurements)
        with path.open('rb') as f:
            digest = hashlib.file_digest(f, 'sha256').hexdigest()
        medians = {name: {k: statistics.median(row[k] for row in values) for k in values[0]}
                   for name, values in runs.items()}
        print(json.dumps(dict(file=str(path), sha256=digest, threads=args.threads, medians=medians, runs=runs)), flush=True)


if __name__ == '__main__':
    main()
