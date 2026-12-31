#!/usr/bin/env python3
"""Compare allocation/row copying, reused row copying and reused bulk copying."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import time


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', type=Path, action='append', required=True)
    parser.add_argument('--file', type=Path, action='append', required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    binaries = [p.resolve(strict=True) for p in args.binary]
    files = [p.resolve(strict=True) for p in args.file]
    report = dict(schema=1, system=platform.platform(), cpu_count=os.cpu_count(),
                  note='Hot-source copy microbenchmark; no demux/decode, GPU or audio time in samples.',
                  binaries={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in binaries},
                  files={str(p): hashlib.sha256(p.read_bytes()).hexdigest() for p in files}, runs=[])
    for rotation in range(3):
        for media in files:
            for index, binary in enumerate(binaries):
                label = f'{index}-{media.stem}-{rotation}'
                command = [str(binary), str(media), str(rotation)]
                before = time.monotonic()
                load = os.getloadavg()
                result = subprocess.run(command, capture_output=True, text=True, timeout=90)
                (args.output / f'{label}.stdout.log').write_text(result.stdout)
                (args.output / f'{label}.stderr.log').write_text(result.stderr)
                assert result.returncode == 0, (command, result.stderr, result.stdout)
                rows = [dict(word.split('=', 1) for word in line.split()[1:])
                        for line in result.stdout.splitlines() if line.startswith('frame-copy ')]
                assert len(rows) == 3 and {r['mode'] for r in rows} == {'allocate-rows', 'reuse-rows', 'reuse-bulk'}, rows
                assert len({r['checksum'] for r in rows}) == len({r['bytes'] for r in rows}) == 1, rows
                for row in rows:
                    assert int(row['samples']) == 120 and int(row['bytes']) > 0, row
                    reused = row['mode'] != 'allocate-rows'
                    assert int(row['allocations']) == (0 if reused else 120), row
                    assert int(row['reuses']) == (120 if reused else 0), row
                    assert 0 < int(row['peak_bytes']) <= 192 * 1024 * 1024, row
                    assert all(math.isfinite(float(v)) and float(v) >= 0 for k, v in row.items() if k.endswith('_ms')), row
                report['runs'].append(dict(binary=str(binary), media=str(media), rotation=rotation,
                                           load_start=load, load_end=os.getloadavg(),
                                           elapsed_s=time.monotonic() - before, measurements=rows))
                (args.output / 'results.json').write_text(json.dumps(report, indent=2) + '\n')
    for media in files:
        for binary in binaries:
            runs = [r for r in report['runs'] if r['binary'] == str(binary) and r['media'] == str(media)]
            for mode in ('allocate-rows', 'reuse-rows', 'reuse-bulk'):
                values = [next(row for row in r['measurements'] if row['mode'] == mode) for r in runs]
                wall = statistics.median(float(row['wall_avg_ms']) for row in values)
                copy = statistics.median(float(row['copy_avg_ms']) for row in values)
                print(f'{binary.parent.name} {media.name} {mode}: median wall={wall:.3f}ms copy={copy:.3f}ms')
    print(f'Results: {args.output / "results.json"}')


if __name__ == '__main__':
    main()
