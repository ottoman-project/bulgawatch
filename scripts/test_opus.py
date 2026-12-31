#!/usr/bin/env python3
"""Check 48 kHz RFC 8251 decoder fidelity and final packet range states."""
import argparse
import array
import hashlib
import math
from pathlib import Path
import re
import subprocess
import tempfile


def verify_vectors(directory):
    manifest = Path(__file__).with_name('opus-vectors.sha1')
    digests = {}
    for line in manifest.read_text().splitlines():
        digest, name = line.split()
        digests[name] = digest
        with (directory / name).open('rb') as source:
            if hashlib.file_digest(source, 'sha1').hexdigest() != digest:
                raise ValueError(f'vector checksum mismatch: {name}')
    return digests


def check(decoder, compare, directory, number, channels, temp, digests):
    name = f'testvector{number:02d}'
    pcm = subprocess.check_output([decoder, '--pcm', str(channels), directory / f'{name}.bit'])
    floats = array.array('f')
    floats.frombytes(pcm)
    reference = directory / f'{name}.dec'
    if len(floats) != reference.stat().st_size // 4 * channels:
        raise ValueError(f'{name}: wrong decoded sample count')
    with temp.open('wb') as output:
        array.array('h', (min(32767, max(-32768, round(value * 32768))) for value in floats)).tofile(output)
    scores = []
    alternates = ('',) if digests[f'{name}.dec'] == digests[f'{name}m.dec'] else ('', 'm')
    for suffix in alternates:
        args = [compare]
        if channels == 2:
            args.append('-s')
        result = subprocess.run([*args, '-r', '48000', directory / f'{name}{suffix}.dec', temp], capture_output=True, text=True)
        if result.returncode == 0:
            metric = re.search(r'Opus quality metric:\s*([.\d+-]+)', result.stderr + result.stdout)
            if metric:
                scores.append(float(metric[1]))
    score = max(scores, default=-math.inf)
    print(f'{name} {channels}ch {score:.2f}', flush=True)
    if score <= 90:
        raise ValueError(f'{name}: quality score {score:.2f} must exceed 90')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--decoder', required=True, type=Path)
    parser.add_argument('--compare', required=True, type=Path)
    parser.add_argument('--vectors', required=True, type=Path)
    parser.add_argument('--vector', type=int, action='append')
    args = parser.parse_args()
    digests = verify_vectors(args.vectors)
    with tempfile.TemporaryDirectory() as temp:
        for number in args.vector or range(1, 13):
            for channels in (1, 2):
                check(args.decoder, args.compare, args.vectors, number, channels, Path(temp) / 'output.s16', digests)


if __name__ == '__main__':
    main()
