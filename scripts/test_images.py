"""Still picture decoders: every PNG layout against known samples, and FFmpeg."""
import argparse
import base64
import random
import struct
import subprocess
import tempfile
import zlib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from probe_status import INVALID_INPUT, TOO_LARGE, UNSUPPORTED


def run(*args):
    return subprocess.check_output([str(a) for a in args], timeout=150)


def status(*args):
    return subprocess.run([str(a) for a in args], stdout=subprocess.DEVNULL, timeout=60).returncode


PASSES = [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4), (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
CHANNELS = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}


def chunk(kind, data):
    return struct.pack('>I', len(data)) + kind + data + struct.pack('>I', zlib.crc32(kind + data))


def paeth(a, b, c):
    p = a + b - c
    return min((abs(p - a), 0, a), (abs(p - b), 1, b), (abs(p - c), 2, c))[2]


def filtered(rows, step, rng):
    out = b''
    above = None
    for row in rows:
        kind = rng.randrange(5)
        top = above or bytes(len(row))
        out += bytes([kind])
        line = bytearray()
        for i, v in enumerate(row):
            a = row[i - step] if i >= step else 0
            b = top[i]
            c = top[i - step] if i >= step else 0
            line.append((v - (0, a, b, (a + b) // 2, paeth(a, b, c))[kind]) & 255)
        out += line
        above = row
    return out


def pack(samples, depth):
    if depth == 16:
        return b''.join(struct.pack('>H', s) for s in samples)
    word = 0
    for s in samples:
        word = word << depth | s
    pad = -len(samples) * depth % 8
    return (word << pad).to_bytes((len(samples) * depth + pad) // 8, 'big')


def png(width, height, depth, color, pixels, *, interlaced=False, extra=(), level=6, strategy=0, split=0, seed=1):
    rng = random.Random(seed)
    step = max(1, CHANNELS[color] * depth // 8)
    data = b''
    for x0, y0, dx, dy in PASSES if interlaced else [(0, 0, 1, 1)]:
        rows = [pack([s for p in pixels[y][x0::dx] for s in p], depth) for y in range(y0, height, dy)]
        if rows and rows[0]:
            data += filtered(rows, step, rng)
    z = zlib.compressobj(level, zlib.DEFLATED, 15, 8, strategy)
    data = z.compress(data) + z.flush()
    split = split or len(data)
    out = b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', width, height, depth, color, 0, 0, interlaced))
    out += b''.join(chunk(*e) for e in extra)
    out += b''.join(chunk(b'IDAT', data[i:i+split]) for i in range(0, len(data), split))
    return out + chunk(b'IEND', b'')


def planes(rgb, depth):
    form = '<H' if depth == 16 else 'B'
    return b''.join(struct.pack(form, p[c]) for c in (1, 2, 0) for row in rgb for p in row)


def over(v, a, top):
    return (v * a + top // 2) // top


def png_layouts(root, a):
    rng = random.Random(7)
    count = 0
    for color, depths in {0: (1, 2, 4, 8, 16), 2: (8, 16), 3: (1, 2, 4, 8), 4: (8, 16), 6: (8, 16)}.items():
        for depth in depths:
            for width, height, interlaced in ((1, 1, 0), (1, 1, 1), (3, 5, 1), (19, 13, 0), (19, 13, 1), (67, 34, 0), (64, 33, 1)):
                top = (1 << depth) - 1
                value = [rng.randint(0, top) for _ in range(CHANNELS[color])]
                pixels = []
                for _ in range(height):
                    row = []
                    for _ in range(width):
                        if rng.random() < 0.3:
                            value = [rng.randint(0, top) for _ in range(CHANNELS[color])]
                        row.append(tuple(value))
                    pixels.append(row)
                extra = []
                palette = [tuple(rng.randrange(256) for _ in range(3)) for _ in range(top + 1)] if color == 3 else []
                alphas = [rng.randrange(256) for _ in range(len(palette) // 2)]
                key = None
                if color == 3:
                    extra = [(b'PLTE', bytes(v for p in palette for v in p)), (b'tRNS', bytes(alphas))]
                elif color in (0, 2) and count % 2:
                    key = pixels[height // 2][width // 2]
                    extra = [(b'tRNS', b''.join(struct.pack('>H', v) for v in key))]
                extra.append((b'tEXt', b'Comment\0x'))
                full = 65535 if depth == 16 else 255

                def shown(p):
                    if color == 3:
                        alpha = alphas[p[0]] if p[0] < len(alphas) else 255
                        return tuple(over(v, alpha, 255) for v in palette[p[0]])
                    if p == key:
                        return 0, 0, 0
                    if depth < 8:
                        return (p[0] * 255 // top,) * 3
                    c = p[:3] if color in (2, 6) else (p[0],) * 3
                    return tuple(over(v, p[-1], full) for v in c) if color in (4, 6) else c
                path = root / f'layout{color}-{depth}-{width}-{interlaced}.png'
                path.write_bytes(png(width, height, depth, color, pixels, interlaced=bool(interlaced), extra=extra,
                                     level=(0, 1, 6, 9)[count % 4], strategy=(0, zlib.Z_FIXED, zlib.Z_HUFFMAN_ONLY, zlib.Z_RLE)[count // 4 % 4],
                                     split=(0, 7, 100)[count % 3], seed=count))
                got = run(a.decoder, path)
                assert got == planes([[shown(p) for p in row] for row in pixels], depth), path.name
                count += 1
    return f'{count} PNG layouts'


def png_ffmpeg(root, a):
    for form, out in (('rgb24', 'gbrp'), ('rgb48be', 'gbrp16le'), ('gray', 'gbrp'), ('pal8', 'gbrp')):
        path = root / f'ff-{form}.png'
        run(a.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', 'testsrc2=s=641x363,noise=alls=20', '-frames:v', 1, '-pix_fmt', form, path)
        want = run(a.ffmpeg, '-v', 'error', '-i', path, '-pix_fmt', out, '-f', 'rawvideo', '-')
        assert run(a.decoder, path) == want, form
    return 'PNG files from FFmpeg'


def png_bad(root, a):
    good = png(20, 20, 8, 2, [[(x, y, 9) for x in range(20)] for y in range(20)])
    path = root / 'bad.png'
    def header(*fields):
        return good[:8] + chunk(b'IHDR', struct.pack('>IIBBBBB', *fields)) + good[33:]
    cases = {
        'cut': good[:-30], 'empty data': good.replace(b'IDAT', b'IDAX'), 'checksum': good[:50] + b'\0' + good[51:],
        'depth': header(20, 20, 3, 2, 0, 0, 0), 'zero': header(0, 20, 8, 2, 0, 0, 0),
        'more rows than data': header(20, 21, 8, 2, 0, 0, 0), 'fewer rows than data': header(20, 19, 8, 2, 0, 0, 0),
        'no palette': header(20, 20, 8, 3, 0, 0, 0),
    }
    for name, data in cases.items():
        path.write_bytes(data)
        assert status(a.decoder, path) == INVALID_INPUT, name
    path.write_bytes(header(16384, 16384, 16, 6, 0, 0, 0))
    assert status(a.decoder, path) == TOO_LARGE
    path.write_bytes(header(16385, 1, 8, 2, 0, 0, 0))
    assert status(a.decoder, path) == TOO_LARGE
    path.write_bytes(png(4, 4, 8, 2, [[(1, 2, 3)] * 4] * 4, extra=[(b'cICP', bytes([9, 16, 0, 1]))]))
    assert run(a.decoder, '--info', path).split()[7:9] == [b'9', b'16']
    return 'PNG errors'


def ppm(data):
    head = data.split(b'\n', 3)
    kind, (width, height), pixels = head[0], head[1].split(), head[3]
    return kind, int(width), int(height), pixels


def picture(root, a, form='ppm', size='227x149', name='source'):
    path = root / f'{name}.{form}'
    run(a.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', f'testsrc2=s=1024x768,noise=alls=12,format=rgb24,crop={size.replace("x", ":")}:0:0', '-frames:v', 1, path)
    return path


def near(got, want, limit, name):
    assert len(got) == len(want), (name, len(got), len(want))
    worst = max((abs(x - y) for x, y in zip(got, want)), default=0)
    assert worst <= limit, (name, worst)


def jpeg_exact(root, a):
    if not a.cjpeg or not a.djpeg:
        return 'no cjpeg and djpeg: exact JPEG checks skipped'
    source = picture(root, a, name='exact')
    count = 0
    for shape in (['-grayscale'], ['-rgb', '-sample', '1x1']):
        for quality in (3, 50, 92, 100):
            for mode in ([], ['-progressive'], ['-optimize', '-restart', '3B'], ['-progressive', '-restart', '1']):
                path = root / 'exact.jpg'
                run(a.cjpeg, *shape, '-quality', quality, *mode, '-outfile', path, source)
                kind, width, height, pixels = ppm(run(a.djpeg, '-dct', 'int', path))
                got = run(a.decoder, path)
                if kind == b'P5':
                    half = (width + 1) // 2 * ((height + 1) // 2)
                    want = pixels + bytes([128]) * (2 * half)
                else:
                    want = pixels[1::3] + pixels[2::3] + pixels[0::3]
                assert got == want, (shape, quality, mode)
                count += 1
    return f'{count} exact JPEG files'


def jpeg_ffmpeg(root, a):
    count = 0
    source = picture(root, a, name='planes')
    for sample, form in (('2x2', 'yuvj420p'), ('2x1', 'yuvj422p'), ('1x1', 'yuvj444p'), ('1x2', 'yuvj440p'), ('4x1', 'yuvj411p')):
        for mode in ([], ['-progressive'], ['-restart', '2']):
            if not a.cjpeg:
                continue
            path = root / 'planes.jpg'
            run(a.cjpeg, '-quality', 90, '-sample', sample, *mode, '-outfile', path, source)
            got = run(a.decoder, path)
            want = run(a.ffmpeg, '-v', 'error', '-idct', 'int', '-i', path, '-f', 'rawvideo', '-')
            if form in ('yuvj440p', 'yuvj411p'):
                w, h = 227, 149
                sx, sy = (1, 2) if form == 'yuvj440p' else (4, 1)
                cw, ch = -(-w // sx), -(-h // sy)
                wide = want[:w*h]
                for i in range(2):
                    plane = want[w*h+i*cw*ch:][:cw*ch]
                    wide += b''.join(bytes(plane[y//sy*cw+x//sx] for x in range(w)) for y in range(h))
                want = wide
            near(got, want, 2, (sample, mode))
            count += 1
    for form in ('yuvj420p', 'yuvj422p', 'yuvj444p'):
        path = root / 'ff.jpg'
        run(a.ffmpeg, '-v', 'error', '-y', '-i', source, '-pix_fmt', form, '-q:v', 4, path)
        near(run(a.decoder, path), run(a.ffmpeg, '-v', 'error', '-i', path, '-f', 'rawvideo', '-'), 2, form)
        count += 1
    return f'{count} JPEG files against FFmpeg'


def segment(kind, data):
    return bytes([255, kind]) + struct.pack('>H', len(data) + 2) + data


def jpeg_special(root, a):
    source = picture(root, a, name='special', size='160x96')
    path = root / 'special.jpg'
    run(a.ffmpeg, '-v', 'error', '-y', '-i', source, '-pix_fmt', 'yuvj420p', '-huffman', 'default', '-q:v', 3, path)
    good = path.read_bytes()
    want = run(a.decoder, path)
    data, at = good[:2], 2
    while good[at+1] != 0xda:
        size = 2 + struct.unpack_from('>H', good, at + 2)[0]
        if good[at+1] != 0xc4:
            data += good[at:at+size]
        at += size
    path.write_bytes(data + good[at:])
    assert run(a.decoder, path) == want
    for order in '<>':
        tiff = {'<': b'II', '>': b'MM'}[order] + struct.pack(order + 'HIHHHIHHI', 42, 8, 1, 0x112, 3, 1, 6, 0, 0)
        path.write_bytes(good[:2] + segment(0xe1, b'Exif\0\0' + tiff) + good[2:])
        assert run(a.decoder, '--info', path).split()[-1] == b'6'
    path.write_bytes(good[:len(good)//2])
    got = run(a.decoder, path)
    assert got[:160*16] == want[:160*16] and got[160*95:160*96] == bytes([128]) * 160
    for name, data in {'start': good[:20], 'header': good[:200], 'no data': good[:at+14]}.items():
        path.write_bytes(data)
        assert status(a.decoder, path) == INVALID_INPUT, name
    if a.cjpeg:
        run(a.cjpeg, '-restart', '1', '-outfile', path, source)
        data = path.read_bytes()
        want = run(a.decoder, path)
        first, second = data.index(b'\xff\xd1'), data.index(b'\xff\xd2')
        path.write_bytes(data[:first] + data[second:])
        got = run(a.decoder, path)
        assert got[:160*32] == want[:160*32] and got[160*48:160*96] == want[160*48:160*96] and got != want
        run(a.cjpeg, '-arithmetic', '-outfile', path, source)
        assert status(a.decoder, path) == UNSUPPORTED
    return 'JPEG tables, orientation and damage'


def jpeg_inks(root, a):
    if not a.cjpeg:
        return 'no cjpeg: CMYK skipped'
    levels = (200, 90, 30, 220)
    scans, head = [], None
    for level in levels:
        gray = root / 'ink.pgm'
        gray.write_bytes(b'P5 16 16 255\n' + bytes([level]) * 256)
        data = run(a.cjpeg, '-grayscale', '-quality', 100, gray)
        at = data.index(b'\xff\xda')
        scans.append(data[at+10:-2])
        head = data[:at]
    at = head.index(b'\xff\xc0')
    size = 2 + struct.unpack_from('>H', head, at + 2)[0]
    frame = segment(0xc0, struct.pack('>BHHB', 8, 16, 16, 4) + b''.join(bytes([i + 1, 0x11, 0]) for i in range(4)))
    body = b''.join(segment(0xda, bytes([1, i + 1, 0, 0, 63, 0])) + s for i, s in enumerate(scans)) + b'\xff\xd9'
    c, m, y, k = levels
    path = root / 'ink.jpg'
    for adobe, want in ((0, (c*k, m*k, y*k)), (None, ((255-c)*(255-k), (255-m)*(255-k), (255-y)*(255-k)))):
        extra = b'' if adobe is None else segment(0xee, b'Adobe' + bytes([0, 100, 0, 0, 0, 0, adobe]))
        path.write_bytes(head[:2] + extra + head[2:at] + frame + head[at+size:] + body)
        r, g, b = [(v + 127) // 255 for v in want]
        assert run(a.decoder, path) == bytes([g]) * 256 + bytes([b]) * 256 + bytes([r]) * 256, adobe
    return 'CMYK'


def blended(rgba):
    return b''.join(bytes(over(v, k, 255) for v, k in zip(rgba[c::4], rgba[3::4])) for c in (1, 2, 0))


def rgba(root, a, name, size, colors=None, alpha=True):
    w, h = size
    rng = random.Random(w * h)
    palette = [tuple(rng.randrange(256) for _ in range(3)) + (rng.choice((255, 255, 0, 90)) if alpha else 255,) for _ in range(colors or 1)]
    rows = []
    for y in range(h):
        row = []
        for x in range(w):
            if colors:
                row.append(palette[(x // 3 + y // 5 * 7 + (rng.random() < 0.05)) % colors])
            else:
                row.append((x * 2 & 255, y * 3 & 255, (x + y) & 255 if x < w // 2 else rng.randrange(256),
                            min(255, x * 4) if alpha else 255))
        rows.append(row)
    path = root / f'{name}.png'
    path.write_bytes(png(w, h, 8, 6, rows))
    return path


def webp_lossless(root, a):
    if not a.cwebp or not a.dwebp:
        return 'no cwebp and dwebp: WebP skipped'
    count = 0
    path = root / 'lossless.webp'
    for size, colors, alpha in (((131, 77), None, True), ((131, 77), None, False), ((64, 40), 2, True), ((65, 41), 4, True),
                                ((67, 43), 16, False), ((90, 90), 200, True), ((1, 1), 1, False), ((1, 50), 3, False), ((300, 2), None, True)):
        source = rgba(root, a, 'lossless', size, colors, alpha)
        for level in (0, 3, 6, 9):
            run(a.cwebp, '-quiet', '-z', level, '-exact', source, '-o', path)
            pixels = run(a.dwebp, '-quiet', '-pam', path, '-o', '-').split(b'ENDHDR\n', 1)[1]
            if len(pixels) == size[0] * size[1] * 3:
                pixels = b''.join(pixels[i:i+3] + b'\xff' for i in range(0, len(pixels), 3))
            assert run(a.decoder, path) == blended(pixels), (size, colors, level)
            count += 1
    source = picture(root, a, name='photo', size='801x603')
    run(a.cwebp, '-quiet', '-lossless', source, '-o', path)
    want = source.read_bytes().split(b'\n', 3)[3]
    assert run(a.decoder, path) == want[1::3] + want[2::3] + want[0::3]
    return f'{count + 1} lossless WebP files'


def webp_lossy(root, a):
    if not a.cwebp or not a.dwebp:
        return 'no cwebp and dwebp: WebP skipped'
    path = root / 'lossy.webp'
    count = 0
    source = picture(root, a, name='lossy', size='227x149')
    for options in ([], ['-q', '5', '-segments', '1'], ['-q', '100', '-noasm'], ['-f', '60', '-nostrong'], ['-m', '6']):
        run(a.cwebp, '-quiet', *options, source, '-o', path)
        assert run(a.decoder, path) == run(a.dwebp, '-quiet', '-nofancy', '-yuv', path, '-o', '-'), options
        count += 1
    for size in ('16x16', '1x1', '5x40', '16x33', '40x3'):
        run(a.cwebp, '-quiet', picture(root, a, name='narrow', size=size), '-o', path)
        assert run(a.decoder, path) == run(a.dwebp, '-quiet', '-nofancy', '-yuv', path, '-o', '-'), size
        count += 1
    source = rgba(root, a, 'clear', (131, 77))
    w, h = 131, 77
    for options in (['-alpha_filter', 'none'], ['-alpha_filter', 'best'], ['-alpha_filter', 'fast'], ['-alpha_method', '0'], ['-alpha_q', '20']):
        run(a.cwebp, '-quiet', *options, source, '-o', path)
        data = run(a.dwebp, '-quiet', '-yuv', path, '-o', '-')
        size = w * h + 2 * ((w + 1) // 2 * ((h + 1) // 2))
        assert len(data) == size + w * h
        got = run(a.decoder, path)

        def fade(v, zero, k):
            d = (v - zero) * k
            return zero + (-((-d + 127) // 255) if d < 0 else (d + 127) // 255)
        assert got[:w*h] == bytes(max(0, fade(v, 16, k)) for v, k in zip(data, data[size:])), options
        assert len(got) == size
        count += 1
    still = path.read_bytes()
    body = still[12+18:]
    frame = b'ANMF' + struct.pack('<I', 16 + len(body)) + bytes(16) + body
    path.write_bytes(b'RIFF' + struct.pack('<I', 4 + 18 + len(frame)) + still[8:30] + frame)
    assert run(a.decoder, path) == got
    tiff = b'II' + struct.pack('<HIHHHIHHI', 42, 8, 1, 0x112, 3, 1, 3, 0, 0)
    data = still + b'EXIF' + struct.pack('<I', len(tiff)) + tiff
    path.write_bytes(data[:4] + struct.pack('<I', len(data) - 8) + data[8:])
    assert run(a.decoder, '--info', path).split()[-1] == b'3'
    return f'{count} lossy WebP files'


def damage(root, a):
    rows = [[(x * 3 & 255, y * 5 & 255, x * y & 255, 200) for x in range(40)] for y in range(40)]
    for name, data in {'plain.png': png(40, 40, 8, 6, rows), 'laced.png': png(40, 40, 8, 6, rows, interlaced=True, level=1)}.items():
        (root / name).write_bytes(data)
    names = ['plain.png', 'laced.png']
    source = picture(root, a, name='damage', size='64x48')
    for name, options in {'base.jpg': [], 'steps.jpg': ['-progressive'], 'restart.jpg': ['-restart', '2B']}.items():
        if a.cjpeg:
            run(a.cjpeg, *options, '-outfile', root / name, source)
            names.append(name)
    for name, options in {'loss.webp': ['-lossless'], 'lossy.webp': [], 'few.webp': ['-lossless', '-z', '9']}.items():
        if a.cwebp:
            run(a.cwebp, '-quiet', *options, rgba(root, a, 'source', (64, 48), 9 if 'few' in name else None), '-o', root / name)
            names.append(name)
    for name in names:
        path = root / name
        run(a.decoder, '--damage', a.rounds, path)
    return 'damaged files'


def covers(root, a):
    art = root / 'art.png'
    run(a.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'color=red:s=60x40', '-frames:v', '1', art)
    data = art.read_bytes()
    block = struct.pack('>II', 3, 9) + b'image/png' + struct.pack('>IIIIII', 0, 60, 40, 24, 0, len(data)) + data
    comment = ['-metadata', 'METADATA_BLOCK_PICTURE=' + base64.b64encode(block).decode()]
    attached = ['-i', art, '-map', '0', '-map', '1', '-c:v', 'copy', '-disposition:v', 'attached_pic']
    rng = random.Random(5)
    for name, options in {
        '3.mp3': [*attached, '-id3v2_version', '3'], '4.mp3': [*attached, '-id3v2_version', '4'], 'a.m4a': attached, 'a.flac': attached,
        'a.opus': comment, 'a.ogg': [*comment, '-c:a', 'flac', '-f', 'ogg'],
        'a.mka': ['-attach', art, '-metadata:s:t', 'mimetype=image/png', '-c:a', 'flac'],
    }.items():
        path = root / name
        run(a.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=0.1', *options, path)
        assert run(a.decoder, '--cover', path) == b'60 40\n', name
        whole = path.read_bytes()
        for round in range(a.rounds // 8):
            copy = bytearray(whole)
            for _ in range(rng.randrange(1, 5)):
                copy[rng.randrange(min(len(copy), rng.choice((64, 600, 1 << 30))))] = rng.choice((0, 255, rng.randrange(256)))
            if round % 4 == 0:
                del copy[rng.randrange(len(copy)):]
            path.write_bytes(copy)
            assert status(a.decoder, '--cover', path) >= 0, (name, round)
    return 'covers'


def group(directory, a, f):
    root = Path(directory) / f.__name__
    root.mkdir()
    return f(root, a)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--decoder', required=True)
    p.add_argument('--ffmpeg', required=True)
    p.add_argument('--cjpeg')
    p.add_argument('--djpeg')
    p.add_argument('--cwebp')
    p.add_argument('--dwebp')
    p.add_argument('--rounds', type=int, default=400)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(3) as pool:
        for done in [pool.submit(group, directory, a, f) for f in (png_layouts, png_ffmpeg, png_bad, jpeg_exact, jpeg_ffmpeg, jpeg_special, jpeg_inks, webp_lossless, webp_lossy, damage, covers)]:
            print(done.result())


if __name__ == '__main__':
    main()
