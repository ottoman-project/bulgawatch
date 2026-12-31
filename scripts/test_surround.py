#!/usr/bin/env python3
"""Play a different tone in each speaker and find it again at the fake device."""
import argparse
import array
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor

NAMES = {0x1: 'FL', 0x2: 'FR', 0x4: 'FC', 0x8: 'LFE', 0x10: 'BL', 0x20: 'BR', 0x100: 'BC', 0x200: 'SL', 0x400: 'SR'}
TONES = {0x1: 500, 0x2: 700, 0x4: 900, 0x8: 100, 0x10: 1100, 0x20: 1300, 0x100: 1900, 0x200: 1500, 0x400: 1700}
STEREO, QUAD, FIVE, FIVE_SIDE, SEVEN = 0x3, 0x33, 0x3f, 0x60f, 0x63f
RATE = 48000


def speakers(mask):
    return [bit for bit in sorted(NAMES) if mask & bit]


def level(samples, frequency):
    a = b = 0.0
    for i, x in enumerate(samples):
        angle = 2 * math.pi * frequency * i / RATE
        a += x * math.cos(angle)
        b += x * math.sin(angle)
    return 2 * math.hypot(a, b) / len(samples)


def heard(pcm, mask, start, tones=TONES):
    width = len(speakers(mask))
    frames = pcm[start * width:(start + 4800) * width]
    assert len(frames) == 4800 * width, 'too little output'
    return {out: {bit: level(frames[i::width], tones[bit]) for bit in tones} for i, out in enumerate(speakers(mask))}


def expect(found, mask, routes, what):
    for out in speakers(mask):
        loud = {bit for bit, x in found[out].items() if x > .01}
        assert loud == routes[out], (what, NAMES[out], [NAMES[b] for b in loud], [NAMES[b] for b in routes[out]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', required=True)
    parser.add_argument('--ffmpeg', default='ffmpeg')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)

        def make(name, mask, seconds, *codec):
            tones = '|'.join(f'0.1*sin(2*PI*{TONES[b]}*t)' for b in speakers(mask))
            path = root / name
            subprocess.run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', f'aevalsrc={tones}:s={RATE}:d={seconds}:c={mask:#x}',
                            *codec, str(path)], check=True)
            return path

        def play(path, engine, device, *options, move=None):
            capture = root / f'{path.stem}-{engine}-{device:x}-{"".join(options)}-{move or ""}.pcm'
            env = dict(os.environ, BULGAWATCH_TEST_AUDIO_LAYOUT=hex(device), BULGAWATCH_TEST_PCM=str(capture))
            if move:
                env['BULGAWATCH_TEST_AUDIO_MOVE'] = move
            done = subprocess.run([args.binary, '--media-engine', engine, '--audio-only', *options, str(path)], env=env,
                                  capture_output=True, text=True, timeout=60)
            assert done.returncode == 0, (path.name, engine, done.returncode, done.stdout[-500:], done.stderr[-500:])
            return capture.read_bytes(), done.stdout

        def floats(data):
            return array.array('f', data[:len(data) // 4 * 4])

        five = make('five.wav', FIVE, 1, '-c:a', 'pcm_f32le')
        side = make('side.wav', FIVE_SIDE, 1, '-c:a', 'pcm_s16le')
        seven = make('seven.wav', SEVEN, 1, '-c:a', 'pcm_s16le')
        stereo = make('stereo.wav', STEREO, 1, '-c:a', 'pcm_s16le')
        long = make('long.wav', FIVE, 3, '-c:a', 'pcm_s16le')
        same = lambda mask: {b: {b} for b in speakers(mask)}
        cases = [
            (five, FIVE, (), FIVE, same(FIVE)),
            (seven, SEVEN, (), SEVEN, same(SEVEN)),
            (side, FIVE, (), FIVE, {**same(FIVE), 0x10: {0x200}, 0x20: {0x400}}),
            (stereo, FIVE, (), FIVE, {b: {b} if b & STEREO else set() for b in speakers(FIVE)}),
            (five, STEREO, (), STEREO, {0x1: {0x1, 0x4, 0x10}, 0x2: {0x2, 0x4, 0x20}}),
            (seven, QUAD, (), QUAD, {0x1: {0x1, 0x4}, 0x2: {0x2, 0x4}, 0x10: {0x10, 0x200}, 0x20: {0x20, 0x400}}),
            (five, STEREO, ('--audio-channels', '5.1'), FIVE, same(FIVE)),
            (five, FIVE, ('--audio-channels', 'stereo'), STEREO, {0x1: {0x1, 0x4, 0x10}, 0x2: {0x2, 0x4, 0x20}}),
            (five, FIVE, ('--speed', '1.5'), FIVE, same(FIVE)),
        ]

        def check(job):
            engine, (path, device, options, output, routes) = job
            pcm, _ = play(path, engine, device, *options)
            pcm = floats(pcm)
            width = len(speakers(output))
            speed = 1.5 if '--speed' in options else 1
            assert len(pcm) == round(RATE / speed) * width, (path.name, engine, len(pcm), width)
            expect(heard(pcm, output, 12000), output, routes, (path.name, engine, hex(device), options))
            return pcm

        def moved(engine):
            data, log = play(long, engine, FIVE, move=f'1:{STEREO}')
            offset = int(re.search(r'audio-reopen offset=(\d+)', log)[1])
            before, after = floats(data[:offset]), floats(data[offset:])
            expect(heard(before, FIVE, 12000), FIVE, same(FIVE), 'before the move')
            expect(heard(after, STEREO, 12000), STEREO, {0x1: {0x1, 0x4, 0x10}, 0x2: {0x2, 0x4, 0x20}}, 'after the move')
            left = len(after) / 2 / RATE
            # The position is read just before the change, so up to 20 ms can repeat.
            assert 1.85 < left <= 2.02, (engine, 'resumed with', left, 'seconds left')

        def switched(engine):
            whole = root / f'broadcast-{engine}.ts'
            with whole.open('wb') as out:
                for i, mask in enumerate((STEREO, FIVE_SIDE, STEREO)):
                    out.write(make(f'part{i}-{engine}.ts', mask, 1.024, '-c:a', 'ac3', '-b:a', '448k', '-output_ts_offset', str(10+i*1.024)).read_bytes())
            pcm = floats(play(whole, engine, FIVE)[0])
            frames = len(pcm) // len(speakers(FIVE))
            assert abs(frames - 3 * 49152) <= 1536, (engine, frames)
            five = {**same(FIVE), 0x10: {0x200}, 0x20: {0x400}}
            two = {b: {b} if b & STEREO else set() for b in speakers(FIVE)}
            for i, routes in enumerate((two, five, two)):
                expect(heard(pcm, FIVE, i * 49152 + 24000), FIVE, routes, (engine, 'broadcast', i))
            left = pcm[::len(speakers(FIVE))]
            for at in range(4800, frames - 9600, 480):
                assert level(left[at:at + 480], TONES[0x1]) > .05, (engine, 'gap at', at)

        jobs = [(engine, case) for engine in ('native', 'provider') for case in cases]
        with ThreadPoolExecutor(4) as pool:
            results = list(pool.map(check, jobs))
            list(pool.map(moved, ('native', 'provider')))
            list(pool.map(switched, ('native', 'provider')))
        for i, case in enumerate(cases):
            a, b = results[i], results[i + len(cases)]
            assert max(abs(x - y) for x, y in zip(a, b)) < 1e-4, (case[0].name, 'engines differ')
        for bad in (('--audio-channels', '6'), ('--audio-channels', 'auto', '--audio-channels', 'auto')):
            done = subprocess.run([args.binary, *bad, str(five)], capture_output=True, text=True)
            assert done.returncode != 0 and '--audio-channels' in done.stdout + done.stderr, bad
    print(f'{len(jobs)} speaker routings, 2 device changes and 2 broadcasts that change passed')


if __name__ == '__main__':
    main()
