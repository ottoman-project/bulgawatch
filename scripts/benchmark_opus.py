#!/usr/bin/env python3
"""Compare decoder cost on the same RFC 8251 packets, excluding file I/O."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile

from test_opus import verify_vectors

CASES = [('silk-speech', 2, 1, None), ('stereo-celt', 7, 2, None),
         ('hybrid-speech', 5, 2, None), ('mode-switches', 10, 2, None),
         ('2.5-ms-packets', 7, 2, 120), ('120-ms-packets', 11, 2, 5760)]


def measure(command, samples):
    with tempfile.TemporaryFile() as output:
        child = subprocess.Popen(command, stdout=output)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, command)
        output.seek(0)
        rows = [tuple(map(int, line.split())) for line in output]
    selected = [(n, t) for n, _, t in rows if samples is None or n == samples]
    if not selected:
        raise ValueError('benchmark selected no packets')
    fractions = sorted(t * 48000 / (n * 1e9) for n, t in selected)
    return ([(n, r) for n, r, _ in rows],
            dict(packets=len(selected), decode_ms=sum(t for _, t in selected) / 1e6,
                 p99_duration_fraction=fractions[math.ceil(len(fractions) * .99) - 1],
                 cpu_s=usage.ru_utime + usage.ru_stime,
                 peak_rss_mib=usage.ru_maxrss / (1048576 if sys.platform == 'darwin' else 1024)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('native', 'reference', 'vectors'):
        p.add_argument('--' + name, type=Path, required=True)
    p.add_argument('--runs', type=int, default=5)
    p.add_argument('--report-only', action='store_true')
    args = p.parse_args()
    if args.runs < 1:
        p.error('--runs must be positive')
    verify_vectors(args.vectors)
    cpu = platform.processor()
    if sys.platform == 'darwin':
        result = subprocess.run(['/usr/sbin/sysctl', '-n', 'machdep.cpu.brand_string'], capture_output=True, text=True)
        if result.returncode == 0:
            cpu = result.stdout.strip()
    failed = False
    for name, vector, channels, samples in CASES:
        path = args.vectors / f'testvector{vector:02d}.bit'
        runs = {'native': [], 'reference': []}
        expected = None
        for i in range(args.runs + 1):
            for decoder in (('native', 'reference') if i % 2 == 0 else ('reference', 'native')):
                frames, result = measure([getattr(args, decoder), '--benchmark', str(channels), path], samples)
                if expected is not None and frames != expected:
                    raise ValueError(f'{name}: range states or sample counts differ')
                expected = frames
                if i:
                    runs[decoder].append(result)
        summary = {key: {metric: statistics.median(r[metric] for r in values) for metric in values[0]}
                   for key, values in runs.items()}
        ratio = summary['native']['decode_ms'] / summary['reference']['decode_ms']
        passed = ratio <= 1.25 and summary['native']['p99_duration_fraction'] <= .1
        failed |= not passed
        print(json.dumps(dict(case=name, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                              host=platform.platform(), cpu=cpu, reference='libopus 1.6.1',
                              vector=vector, channels=channels, packet_samples=samples,
                              ratio=ratio, passed=passed, medians=summary, runs=runs)), flush=True)
    return int(failed and not args.report_only)


if __name__ == '__main__':
    sys.exit(main())
