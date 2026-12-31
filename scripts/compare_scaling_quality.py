#!/usr/bin/env python3
"""PSNR of Bulga and libswscale against the same filter in double precision.

Only luma is compared, since the two place chroma differently by default.
"""
import argparse
import math
import random
import subprocess
import tempfile
from pathlib import Path
import test_cpu_scaling as oracle

# libswscale's own cubic has C = 0.6. Its Lanczos and area filters differ in
# shape from ours, so only filters with one definition are compared.
oracle.FILTERS['sharper'] = (2, oracle.cubic(0, .6))
CASES = [(name, depth, size, new) for name in ('bicubic', 'bilinear') for depth in (8, 10)
         for size, new in (((256, 144), (128, 72)), ((128, 72), (256, 144)), ((200, 150), (134, 90)), ((160, 90), (214, 120)))]


def smooth(size, depth, rng):
    waves = [(rng.uniform(.01, .9), rng.uniform(.01, .9), rng.uniform(0, 6)) for _ in range(6)]
    out = []
    for y in range(size[1]):
        for x in range(size[0]):
            v = .5+.07*sum(math.sin(a*x+b*y+c) for a, b, c in waves)
            v += .2 if (x//23+y//17) % 2 else -.1
            out.append(round((16+219*min(max(v+rng.gauss(0, .01), 0), 1))*(1 << depth-8)))
    return out


def psnr(got, want, depth):
    error = math.fsum((a-b)**2 for a, b in zip(got, want))/len(want)
    return 10*math.log10(((1 << depth)-1)**2/error)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--native', required=True)
    p.add_argument('--reference', required=True)
    a = p.parse_args()
    rng = random.Random(12)
    worse = 0
    print('filter    bits  size                  Bulga dB  swscale dB')
    with tempfile.TemporaryDirectory() as d:
        source, target = Path(d)/'in', Path(d)/'out'
        for name, depth, size, new in CASES:
            kind, fmt = (2, 2, depth), 'yuv420p' if depth == 8 else 'yuv420p10le'
            luma = smooth(size, depth, rng)
            chroma = [128 << depth-8]*(size[0]//2*(size[1]//2))
            source.write_bytes(oracle.pack([luma, chroma, chroma], depth))
            scores = []
            for ours in (True, False):
                if ours:
                    command = [a.native, '--raw', fmt, f'{size[0]}x{size[1]}', '--size', f'{new[0]}x{new[1]}', '--format', fmt, '--filter', name, '--force', source, target]
                else:
                    command = [a.reference, fmt, *map(str, size), fmt, *map(str, new), name, '1', '1', source, target]
                subprocess.run(command, check=True, stdout=subprocess.DEVNULL)
                data = target.read_bytes()
                got = list(data) if depth == 8 else list(oracle.unwords(data))
                shape = 'sharper' if name == 'bicubic' and not ours else name
                h = oracle.axis(size[0], new[0], 1, 1, 1, 1, False, shape, 1., False)
                v = oracle.axis(size[1], new[1], 1, 1, 1, 1, True, shape, 1., False)
                across = [[math.fsum(luma[y*size[0]+k]*w for k, w in t) for t in h] for y in range(size[1])]
                want = [min(max(math.fsum(across[k][x]*w for k, w in t), 0), (1 << depth)-1) for t in v for x in range(new[0])]
                scores.append(psnr(got, want, depth))
            worse += scores[0] < scores[1]
            print(f'{name:9} {depth:4}  {size[0]}x{size[1]} -> {new[0]}x{new[1]:<5} {scores[0]:9.2f} {scores[1]:11.2f}')
    print(f'{len(CASES)-worse} of {len(CASES)} at least as close to exact arithmetic as swscale')


if __name__ == '__main__':
    main()
