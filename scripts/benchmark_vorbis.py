#!/usr/bin/env python3
"""Time identical in-memory packets against libvorbis, including interleaved output."""
import argparse
import math
from pathlib import Path
from statistics import median
import tempfile

from test_vorbis import fixture, framed, ogg_packets, timings


def measure(native, reference, path, rate, runs):
    totals = [[], []]
    fractions = []
    expected = None
    for trial in range(runs+1):
        for idx in ((0, 1) if trial % 2 == 0 else (1, 0)):
            rows = timings((native, reference)[idx], path)
            counts = [n for n, _ in rows]
            if expected is None:
                expected = counts
            assert counts == expected
            if trial:
                totals[idx].append(sum(t for _, t in rows)*1e-6)
                if idx == 0:
                    latency = sorted(ns*rate/(n*1e9) for n, ns in rows if n)
                    fractions.append(latency[math.ceil(.99*len(latency))-1])
    elapsed, ref = (median(times) for times in totals)
    p99 = median(fractions)
    passed = elapsed < 1000*sum(expected)/rate and p99 < 1
    return elapsed, ref, p99, passed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', type=Path, required=True)
    parser.add_argument('--reference', type=Path, required=True)
    parser.add_argument('--runs', type=int, default=11)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error('--runs must be positive')
    cases = [(1, 48000, 'tone'), (2, 44100, 'tone'), (2, 44100, 'transitions')]
    passed = True
    with tempfile.TemporaryDirectory() as tmp:
        for channels, rate, signal in cases:
            path = Path(tmp)/'packets.bit'
            path.write_bytes(framed(ogg_packets(fixture(args.reference, channels, rate, signal))))
            elapsed, ref, p99, ok = measure(args.native, args.reference, path, rate, args.runs)
            print(f'{channels}ch {rate}Hz {signal}: native {elapsed:.3f} ms, '
                  f'libvorbis {ref:.3f} ms, ratio {elapsed/ref:.3f}, '
                  f'p99 {100*p99:.3f}% of packet duration, {"PASS" if ok else "FAIL"}')
            passed &= ok
    return int(not passed)


if __name__ == '__main__':
    raise SystemExit(main())
