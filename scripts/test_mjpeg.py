import argparse
import random
import struct
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def run(*args):
    return subprocess.check_output([str(a) for a in args], timeout=60)


def near(a, b, limit, name):
    assert len(a) == len(b), (name, len(a), len(b))
    worst = max((abs(x - y) for x, y in zip(a, b)), default=0)
    assert worst <= limit, (name, worst)


def tagged(kind, data):
    return kind + struct.pack('<I', len(data)) + data + b'\0' * (len(data) & 1)


def listed(kind, data):
    return tagged(b'LIST', kind + data)


def avi(streams, chunks, index='idx1', absolute=False, records=False, split=0, scratch=False):
    odml = index in ('odml', 'both')

    def header(super_indexes):
        body = tagged(b'avih', bytes(56))
        for i, (kind, scale, rate, sample, form) in enumerate(streams):
            strh = kind + (b'MJPG' if kind == b'vids' else bytes(4)) + bytes(12) + struct.pack('<IIIIIiI', scale, rate, 0, 0, 0, -1, sample) + bytes(8)
            body += listed(b'strl', tagged(b'strh', strh) + tagged(b'strf', form) +
                           (tagged(b'indx', super_indexes[i]) if odml else b''))
        return listed(b'hdrl', body)

    parts = [chunks[:split], chunks[split:]] if split else [chunks]
    empty = [bytes(24 + 16 * len(parts)) for _ in streams]
    data = b''
    supers = [[] for _ in streams]
    entries = []
    for number, part in enumerate(parts):
        lead = header(empty) if number == 0 else b''
        start = len(data) + 12 + len(lead)
        body = b'movi'
        places = [[] for _ in streams]
        for stream, name, payload in part:
            piece = tagged(name, payload)
            if records:
                piece = listed(b'rec ', piece)
            at = start + 8 + len(body) + (12 if records else 0)
            places[stream].append((at + 8, len(payload)))
            entries.append((name, at, len(payload)))
            body += piece
        if odml:
            for i, place in enumerate(places):
                base = start
                table = struct.pack('<HBBI4sQI', 2, 0, 1, len(place), b'00dc', base, 0)
                table += b''.join(struct.pack('<II', at - base, size) for at, size in place)
                supers[i].append((start + 8 + len(body), len(table) + 8, len(place)))
                body += tagged(b'ix%02d' % i, table)
        movi = tagged(b'LIST', body)
        if scratch:
            movi = b'LIST' + bytes(4) + body
        tail = b''
        if index in ('idx1', 'both') and number == 0:
            base = 0 if absolute else start + 8
            tail = tagged(b'idx1', b''.join(struct.pack('<4sIII', n, 16, at - base, size) for n, at, size in entries))
        data += tagged(b'RIFF', (b'AVI ' if number == 0 else b'AVIX') + lead + movi + tail)
    if odml:
        filled = [struct.pack('<HBBI4s12x', 4, 0, 0, len(s), b'00dc') + b''.join(struct.pack('<QII', *e) for e in s) for s in supers]
        lead = header(filled)
        data = data[:12] + lead + data[12 + len(lead):]
    return data


def main():
    p = argparse.ArgumentParser()
    for name in ('ffmpeg', 'reader'):
        p.add_argument('--' + name, required=True)
    args = p.parse_args()

    def ffmpeg(*options):
        run(args.ffmpeg, '-v', 'error', '-y', *options)

    def planes(path, form):
        return run(args.ffmpeg, '-v', 'error', '-i', path, '-an', '-f', 'rawvideo', '-pix_fmt', form, '-fps_mode', 'passthrough', '-')

    def packets(path):
        lines = run(args.reader, '--packets', path).decode().splitlines()
        return lines, [list(map(int, line.split())) for line in lines if line[0].isdigit()]

    with tempfile.TemporaryDirectory(prefix='bulgawatch-mjpeg-') as directory:
        root = Path(directory)

        def containers(form):
            width, height = 98, 66
            source = ['-f', 'lavfi', '-i', f'testsrc2=s={width}x{height}:r=25:d=0.6', '-c:v', 'mjpeg', '-q:v', '2',
                      '-pix_fmt', form, '-color_range', 'pc']
            count = 0
            for kind, tag in (('mp4', []), ('mov', []), ('mov', ['-tag:v', 'mjpa']), ('mkv', []), ('avi', [])):
                path = root / f'{form}{count}.{kind}'
                count += 1
                ffmpeg(*source, *tag, path)
                expected = planes(path, form)
                actual = run(args.reader, '--video', path)
                near(actual, expected, 2, (form, kind))
                size = len(expected) // 15
                for frame in (0, 7, 14):
                    for how in ('--video', '--video-warm'):
                        after = run(args.reader, how, path, frame * 40 + 1)
                        assert after == actual[frame * size:], (form, kind, frame, len(after) // size)
            print('PASS containers', form)

        def fields():
            whole = root / 'whole.yuv'
            ffmpeg('-f', 'lavfi', '-i', 'testsrc2=s=64x64:r=25:d=0.12', '-pix_fmt', 'yuvj422p', '-f', 'rawvideo', whole)
            halves = {}
            for name in ('top', 'bottom'):
                ffmpeg('-f', 'rawvideo', '-pix_fmt', 'yuvj422p', '-s', '64x64', '-r', '25', '-i', whole, '-vf', f'field={name}',
                       '-c:v', 'mjpeg', '-q:v', '1', '-pix_fmt', 'yuvj422p', '-f', 'image2', root / f'{name}%d.jpg')
                halves[name] = [(root / f'{name}{i}.jpg').read_bytes() for i in (1, 2, 3)]
            still = lambda path: run(args.ffmpeg, '-v', 'error', '-i', path, '-f', 'rawvideo', '-pix_fmt', 'yuvj422p', '-')
            expected = b''
            for i in (1, 2, 3):
                parts = [still(root / f'{name}{i}.jpg') for name in ('top', 'bottom')]
                at = 0
                for stride in (64, 32, 32):
                    for _ in range(32):
                        expected += parts[0][at:at + stride] + parts[1][at:at + stride]
                        at += stride
            form = struct.pack('<IiiHH4sIiiII', 40, 64, 64, 1, 24, b'MJPG', 0, 0, 0, 0, 0)

            def segment(data, polarity):
                body = b'AVI1' + bytes([polarity]) + bytes(9)
                return b'\xff\xd8\xff\xe0' + struct.pack('>H', len(body) + 2) + body + data[2:]
            for name, order in (('plain', ('top', 'bottom')), ('marked', ('bottom', 'top'))):
                chunks = []
                for a, b in zip(halves[order[0]], halves[order[1]]):
                    if name == 'marked':
                        a, b = segment(a, 2), segment(b, 1)
                    chunks.append((0, b'00dc', a + bytes(6) + b))
                path = root / f'{name}.avi'
                path.write_bytes(avi([(b'vids', 1, 25, 0, form)], chunks))
                near(run(args.reader, '--video', path), expected, 2, name)
            path = root / 'cut.avi'
            path.write_bytes(avi([(b'vids', 1, 25, 0, form)], [(0, b'00dc', halves['top'][0] + halves['bottom'][0][:40])]))
            assert len(run(args.reader, '--video', path)) in (64 * 64, 64 * 128)
            print('PASS fields')

        def indexes():
            pictures = root / 'p%d.jpg'
            ffmpeg('-f', 'lavfi', '-i', 'testsrc2=s=48x32:r=10:d=1', '-c:v', 'mjpeg', '-q:v', '4', pictures)
            frames = [(root / f'p{i}.jpg').read_bytes() for i in range(1, 11)]
            form = struct.pack('<IiiHH4sIiiII', 40, 48, 32, 1, 24, b'MJPG', 0, 0, 0, 0, 0)
            wave = struct.pack('<HHIIHH', 1, 2, 8000, 32000, 4, 16)
            streams = [(b'vids', 1, 10, 0, form), (b'auds', 4, 32000, 4, wave)]
            chunks = []
            for i, frame in enumerate(frames):
                chunks.append((0, b'00dc', b'' if i == 4 else frame))
                chunks.append((1, b'01wb', bytes((i * 31 + k) & 255 for k in range(3200))))
            first = None
            for name, options in {
                'plain': {}, 'absolute': {'absolute': True}, 'records': {'records': True}, 'none': {'index': 'none'},
                'bare records': {'index': 'none', 'records': True}, 'odml': {'index': 'odml'}, 'both': {'index': 'both'},
                'two parts': {'index': 'odml', 'split': 9}, 'two parts, no index': {'index': 'none', 'split': 9},
                'interrupted': {'index': 'none', 'scratch': True},
            }.items():
                path = root / 'index.avi'
                path.write_bytes(avi(streams, chunks, **options))
                lines, found = packets(path)
                assert len(found) == 19, (name, len(found))
                assert [p[1] for p in found if p[0] == 0] == [0, 1, 2, 3, 5, 6, 7, 8, 9], name
                assert [p[1] for p in found if p[0] == 1] == [800 * i for i in range(10)], name
                assert 'mjpeg' in lines[0] and 'pcm' in lines[1] and '8000 2' in lines[1], lines[:2]
                assert first is None or found == first, name
                first = found
            sound = run(args.reader, '--audio', path)
            assert len(sound) >= 32000 and len(sound) % 8000 == 0, len(sound)
            data = avi(streams, chunks, index='none')
            for cut in range(len(data) // 2, len(data), 997):
                path.write_bytes(data[:cut])
                assert len(packets(path)[1]) >= 5, cut
            rng = random.Random(3)
            for options in ({}, {'index': 'odml', 'split': 9}, {'index': 'none'}):
                whole = avi(streams, chunks, **options)
                for _ in range(100):
                    copy = bytearray(whole)
                    for _ in range(4):
                        copy[rng.randrange(rng.choice((700, len(copy))))] = rng.choice((0, 255, rng.randrange(256)))
                    path.write_bytes(copy)
                    for mode in ('--packets', '--video'):
                        code = subprocess.run([args.reader, mode, path], stdout=subprocess.DEVNULL, timeout=30).returncode
                        assert code >= 0, code
            print('PASS indexes')

        def sound():
            for name, options in (('constant', ['-b:a', '96k']), ('variable', ['-q:a', '4'])):
                path = root / f'{name}.avi'
                ffmpeg('-f', 'lavfi', '-i', 'testsrc2=s=48x32:r=10:d=2', '-f', 'lavfi', '-i', 'sine=sample_rate=44100:duration=2',
                       '-c:v', 'mjpeg', '-c:a', 'libmp3lame', *options, path)
                raw = root / f'{name}.mp3'
                ffmpeg('-i', path, '-map', '0:a', '-c', 'copy', '-write_xing', '0', '-id3v2_version', '0', raw)
                lines, found = packets(path)
                whole = [p for p in found if p[0] == 1]
                assert 'playable=true' in lines[0] and 'playable=true' in lines[1], lines[:2]
                assert sum(p[5] for p in whole) >= raw.stat().st_size - 1500, (name, len(whole))
                assert all(b[1] - a[1] == 1152 for a, b in zip(whole, whole[1:])), name
                assert len(run(args.reader, '--audio', path)) > 44100 * 2 * 1.9
            print('PASS sound')

        jobs = [lambda f=f: containers(f) for f in ('yuvj420p', 'yuvj422p', 'yuvj444p')] + [fields, indexes, sound]
        with ThreadPoolExecutor(3) as pool:
            done = [pool.submit(j) for j in jobs]
        for job in done:
            job.result()


if __name__ == '__main__':
    main()
