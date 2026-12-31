#!/usr/bin/env python3
"""Check the CPU scaler against independent implementations of its rules.

`Oracle` must match the integer scaler byte for byte. Double precision bounds
the rounding error. Packing changes must match FFmpeg exactly.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import math
import os
from pathlib import Path
import random
import struct
import subprocess
import tempfile
import test_color
import test_quality

from probe_status import INVALID_INPUT, UNSUPPORTED

ONE = 16384


def cubic(b, c):
    def f(x):
        if x < 1:
            return ((12-9*b-6*c)*x**3+(-18+12*b+6*c)*x*x+6-2*b)/6
        return ((-b-6*c)*x**3+(6*b+30*c)*x*x+(-12*b-48*c)*x+8*b+24*c)/6 if x < 2 else 0.
    return f


def lanczos(n):
    sinc = lambda x: 1. if x == 0 else math.sin(math.pi*x)/(math.pi*x)
    return lambda x: sinc(x)*sinc(x/n) if x < n else 0.


def spline36(x):
    if x < 1:
        return ((13/11*x-453/209)*x-3/209)*x+1
    if x < 2:
        return ((-6/11*(x-1)+270/209)*(x-1)-156/209)*(x-1)
    return ((1/11*(x-2)-45/209)*(x-2)+26/209)*(x-2) if x < 3 else 0.


FILTERS = {'bilinear': (1, lambda x: max(0., 1-x)), 'bicubic': (2, cubic(0, .5)), 'cubic:33:33': (2, cubic(.33, .33)),
           'lanczos': (3, lanczos(3)), 'lanczos:2': (2, lanczos(2)), 'lanczos:8': (8, lanczos(8)), 'spline36': (3, spline36),
           'gaussian': (2, lambda x: math.exp(-2*x*x) if x < 2 else 0.), 'area': None, 'nearest': None}


def site(chroma, sub, vertical):
    if sub == 1:
        return 0.
    if chroma in ((3, 4) if vertical else (1, 3, 5)):
        return 0.
    return sub-1. if vertical and chroma in (5, 6) else (sub-1)/2


def axis(source, target, sub_in, sub_out, chroma_in, chroma_out, vertical, name, gain, exact):
    ratio = source/target
    scale = ratio*sub_out/sub_in
    start = ((site(chroma_out, sub_out, vertical)+.5)*ratio-.5-site(chroma_in, sub_in, vertical))/sub_in
    count, n = -(-source//sub_in), -(-target//sub_out)
    rows = []
    for i in range(n):
        center = scale*i+start
        if name == 'nearest' or (count == n and scale == 1 and start == 0):
            rows.append([(min(max(math.floor(center+.5), 0), count-1), math.floor(gain*ONE+.5) if exact else gain)])
            continue
        merged = {}
        if name == 'area':
            low, high = center-scale/2, center+scale/2
            for k in range(math.floor(low)-1, math.ceil(high)+2):
                w = max(0., min(high, k+.5)-max(low, k-.5))
                at = min(max(k, 0), count-1)
                merged[at] = merged.get(at, 0)+w
        else:
            radius, response = FILTERS[name]
            wide = max(1., scale)
            for k in range(math.floor(center-radius*wide)-1, math.ceil(center+radius*wide)+2):
                x = abs(k-center)/wide
                at = min(max(k, 0), count-1)
                merged[at] = merged.get(at, 0)+(response(x) if x < radius else 0.)
        total = math.fsum(merged.values())
        if not exact:
            rows.append([(k, w/total*gain) for k, w in sorted(merged.items())])
            continue
        goal, running, before, row = math.floor(gain*ONE+.5), 0., 0, []
        keys = sorted(merged)
        for k in keys:
            running += merged[k]
            now = goal if k == keys[-1] else math.floor(running/total*goal+.5)
            row.append((k, now-before))
            before = now
        rows.append(row)
    return rows


def codes(depth, full, chroma):
    if full:
        return (1 << depth-1 if chroma else 0), (1 << depth)-1
    return ((128 if chroma else 16) << depth-8), ((224 if chroma else 219) << depth-8)


def clip(v, low, high):
    return min(max(v, low), high)


def plane(samples, width, across, down, depth_in, depth_out, offsets, dither, exact):
    height = len(samples)//width
    rows = []
    for y in range(height):
        row = samples[y*width:(y+1)*width]
        sums = [sum(row[k]*w for k, w in taps) for taps in across]
        if exact:
            sums = [clip((s+(1 << depth_in-1)) >> depth_in, -32768, 32767) for s in sums]
        rows.append(sums)
    out = []
    for y, taps in enumerate(down):
        for x in range(len(across)):
            total = sum(rows[k][x]*w for k, w in taps)
            if exact:
                shift = 28-depth_out
                gain = sum(w for _, w in taps)
                half = 1 << shift-1
                if dither:
                    rank = 0
                    for bit in range(3):
                        a, b = x >> bit & 1, y >> bit & 1
                        rank = rank << 2 | (a ^ b) << 1 | b
                    half = (2*rank+1 << shift) >> 7
                total = (total+(offsets[1] << shift)-gain*(offsets[0] << 14-depth_in)+half) >> shift
            else:
                total += offsets[1]
            out.append(clip(total, 0, (1 << depth_out)-1))
    return out


def yuv_case(source, size, to, new, name, ranges=(False, False), sites=(1, 1), dither=False, exact=True):
    def run(planes):
        result = []
        for part in range(3):
            ci = (source[0], source[1]) if part else (1, 1)
            co = (to[0], to[1]) if part else (1, 1)
            a, b = codes(source[2], ranges[0], part > 0), codes(to[2], ranges[1], part > 0)
            gain = b[1]/a[1]*(1 << source[2])/(1 << to[2]) if exact else b[1]/a[1]
            h = axis(size[0], new[0], ci[0], co[0], *sites, False, name, 1., exact)
            v = axis(size[1], new[1], ci[1], co[1], *sites, True, name, gain, exact)
            offsets = (a[0], b[0]) if exact else (0, b[0]-gain*a[0])
            result.append(plane(planes[part], -(-size[0]//ci[0]), h, v, source[2], to[2], offsets, dither, exact))
        return result
    return run


def pack(planes, depth):
    return b''.join(bytes(p) if depth == 8 else struct.pack(f'<{len(p)}H', *p) for p in planes)


def picture(size, kind, rng, pattern):
    planes = []
    for part in range(3):
        w, h = (-(-size[0]//kind[0]), -(-size[1]//kind[1])) if part else size
        top = (1 << kind[2])-1
        if pattern == 'noise':
            planes.append([rng.randrange(top+1) for _ in range(w*h)])
        elif pattern == 'extremes':
            planes.append([rng.choice((0, top)) for _ in range(w*h)])
        else:
            planes.append([(x*top//max(w-1, 1)+y*7) & top if x < w*2//3 else top//3 for y in range(h) for x in range(w)])
    return planes


def name_of(kind):
    base = 'yuv'+{(2, 2): '420', (2, 1): '422', (1, 2): '440', (1, 1): '444', (4, 1): '411', (4, 4): '410'}[kind[:2]]+'p'
    return base if kind[2] == 8 else f'{base}{kind[2]}le'


class Checks:
    def __init__(self, tool, ffmpeg, folder):
        self.tool, self.ffmpeg, self.folder = tool, ffmpeg, folder

    def scale(self, data, source, size, target, new, *options, status=0):
        key = hashlib.sha1(repr((source, size, target, new, options)).encode()+data).hexdigest()
        a, b = self.folder/f'{key}.in', self.folder/f'{key}.out'
        a.write_bytes(data)
        run = subprocess.run([self.tool, '--force', '--raw', source, f'{size[0]}x{size[1]}', '--format', target,
                              '--size', f'{new[0]}x{new[1]}', *map(str, options), a, b], capture_output=True)
        assert run.returncode == status, (run.returncode, source, size, target, new, options, run.stderr[-500:])
        result = b.read_bytes() if status == 0 else b''
        a.unlink()
        b.unlink(missing_ok=True)
        return result

    def convert(self, data, source, size, target):
        return subprocess.run([self.ffmpeg, '-v', 'error', '-f', 'rawvideo', '-pix_fmt', source, '-s', f'{size[0]}x{size[1]}',
                               '-i', '-', '-f', 'rawvideo', '-pix_fmt', target, '-sws_flags', 'bicubic+accurate_rnd+full_chroma_int+full_chroma_inp', '-'],
                              input=data, stdout=subprocess.PIPE, check=True).stdout

    def exact(self, seed, source, size, to, new, name, ranges, sites, dither, pattern):
        rng = random.Random(seed)
        planes = picture(size, source, rng, pattern)
        tags = [f'--{side}' for side in ('from', 'to')]
        options = ['--filter', name, tags[0], f'1:1:1:{1+ranges[0]}:{sites[0]}', tags[1], f'1:1:1:{1+ranges[1]}:{sites[1]}']
        options += ['--threads', 1+seed % 4]+(['--dither'] if dither else [])
        got = self.scale(pack(planes, source[2]), name_of(source), size, name_of(to), new, *options)
        case = (seed, source, size, to, new, name, ranges, sites, dither, pattern)
        want = yuv_case(source, size, to, new, name, ranges, sites, dither)(planes)
        assert got == pack(want, to[2]), ('integer rules', case, first_difference(got, pack(want, to[2])))
        if not dither:
            real = yuv_case(source, size, to, new, name, ranges, sites, exact=False)(planes)
            worst = max(abs(a-b) for p, q in zip(want, real) for a, b in zip(p, q))
            # Working samples have 14 bits and overshoot is kept, so only
            # rounding remains.
            assert worst <= 1, ('accuracy', case, worst)
            return worst
        return 0.

    def repack(self, a, b, size, seed):
        data = random.Random(seed).randbytes(1 << 20)
        planes = data[:RAW[a](*size)]
        if a in DEEP:
            planes = b''.join(struct.pack('<H', v & (1 << DEEP[a])-1) for v, in struct.iter_unpack('<H', planes))
        # For odd widths FFmpeg leaves the last chroma pair of P01x empty.
        want = p01x(planes, DEEP[a], size, b) if b[:3] == 'p01' and size[0] % 2 else self.convert(planes, a, size, b)
        packed = self.scale(planes, a, size, b, size, '--threads', 1+seed % 3)
        if b in SPARE and size[0] % 2:
            # An odd row ends with room for a luma sample that has no pixel.
            first, word = SPARE[b]
            row = 2*word*(size[0]+1)
            for y in range(size[1]):
                at = (y+1)*row-(2-first)*word
                packed, want = (v[:at]+bytes(word)+v[at+word:] for v in (packed, want))
        assert packed == want, ('repack', a, b, size, first_difference(packed, want))
        assert self.scale(packed, b, size, a, size) == planes, ('unpack', b, a, size)


def p01x(data, depth, size, name):
    v = [n << 16-depth for n, in struct.iter_unpack('<H', data)]
    luma = size[0]*size[1]
    chroma = (len(v)-luma)//2
    pairs = [n for pair in zip(v[luma:luma+chroma], v[luma+chroma:]) for n in pair]
    return struct.pack(f"{'<' if name.endswith('le') else '>'}{len(v)}H", *v[:luma], *pairs)


def first_difference(a, b):
    return next(((i, x, y) for i, (x, y) in enumerate(zip(a, b)) if x != y), (len(a), len(b)))


half = lambda n: (n+1)//2
RAW = {'yuv420p': lambda w, h: w*h+2*half(w)*half(h), 'yuv422p': lambda w, h: w*h+2*half(w)*h, 'yuv444p': lambda w, h: 3*w*h,
       'gbrp': lambda w, h: 3*w*h, 'gbrap': lambda w, h: 4*w*h, 'rgba': lambda w, h: 4*w*h,
       'yuv420p10le': lambda w, h: 2*(w*h+2*half(w)*half(h)), 'yuv420p12le': lambda w, h: 2*(w*h+2*half(w)*half(h)),
       'yuv422p10le': lambda w, h: 2*(w*h+2*half(w)*h), 'yuv444p10le': lambda w, h: 6*w*h, 'gbrp10le': lambda w, h: 6*w*h}
DEEP = {'yuv420p10le': 10, 'yuv420p12le': 12, 'yuv422p10le': 10, 'yuv444p10le': 10, 'gbrp10le': 10}
SPARE = {'yuyv422': (0, 1), 'yvyu422': (0, 1), 'uyvy422': (1, 1), 'y210le': (0, 2)}
REPACK = [('yuv420p', 'nv12'), ('yuv420p', 'nv21'), ('yuv422p', 'nv16'), ('yuv444p', 'nv24'), ('yuv444p', 'nv42'), ('yuv422p', 'yuyv422'),
          ('yuv422p', 'uyvy422'), ('yuv422p', 'yvyu422'), ('gbrp', 'rgb24'), ('gbrp', 'bgr24'), ('gbrap', 'rgba'), ('gbrap', 'bgra'),
          ('rgba', 'argb'), ('rgba', 'abgr'), ('yuv420p10le', 'p010le'), ('yuv420p12le', 'p012le'), ('yuv422p10le', 'p210le'),
          ('yuv444p10le', 'p410le'), ('yuv422p10le', 'y210le'), ('yuv420p10le', 'yuv420p10be'), ('yuv420p10le', 'p010be'), ('gbrp10le', 'x2rgb10le')]


def matrices(c):
    rng = random.Random(5)
    size = (37, 19)
    n = size[0]*size[1]
    for tag, (kr, kb) in test_color.COEFFICIENTS.items():
        for full in (0, 1):
            oy, sy = codes(8, full, False)
            oc, sc = codes(8, full, True)
            data = [rng.choice((0, 255, 128, rng.randrange(256))) for _ in range(3*n)]
            got = c.scale(bytes(data), 'yuv444p', size, 'gbrp', size, '--from', f'1:1:{tag}:{1+full}:1')
            back = c.scale(bytes(data), 'gbrp', size, 'yuv444p', size, '--to', f'1:1:{tag}:{1+full}:1')
            for i in range(n):
                y, u, v = (data[i]-oy)/sy, (data[n+i]-oc)/sc, (data[2*n+i]-oc)/sc
                r, b = y+2*(1-kr)*v, y+2*(1-kb)*u
                g = (y-kr*r-kb*b)/(1-kr-kb)
                for value, k in ((g, 0), (b, 1), (r, 2)):
                    assert abs(got[k*n+i]-clip(255*value, 0, 255)) <= .52, ('to rgb', tag, full, data[i::n], got[i::n])
                g, b, r = (data[k*n+i]/255 for k in range(3))
                y = kr*r+(1-kr-kb)*g+kb*b
                for k, value in enumerate((oy+sy*y, oc+sc*(b-y)/(2-2*kb), oc+sc*(r-y)/(2-2*kr))):
                    assert abs(back[k*n+i]-clip(value, 0, 255)) <= .52, ('to yuv', tag, full, k, back[k*n+i], value)
            ramp = bytes(i*255//(n-1) for i in range(n))
            gray = c.scale(ramp*3, 'gbrp', size, 'yuv420p', (30, 11), '--to', f'1:1:{tag}:{1+full}:1')
            assert set(gray[330:]) == {128}, ('neutral', tag, full, set(gray[330:]))
            for new in (size, (50, 41)):
                rgb = c.scale(ramp+bytes([128])*2*n, 'yuv444p', size, 'rgb24', new, '--from', f'1:1:{tag}:{1+full}:1')
                assert all(rgb[i] == rgb[i+1] == rgb[i+2] for i in range(0, len(rgb), 3)), ('gray', tag, full)


def words(values):
    return struct.pack(f'<{len(values)}H', *values)


def unwords(data):
    return struct.unpack(f'<{len(data)//2}H', data)


def encode(x, transfer):
    if transfer == 16:
        return test_quality.pq(x)
    x = max(x, 0.)
    if transfer == 8:
        return x
    if transfer in (4, 5):
        return x**(1/(2.2 if transfer == 4 else 2.8))
    if transfer == 13:
        return 12.92*x if x <= .0031308 else 1.055*x**(1/2.4)-.055
    slope, alpha, beta = (4., 1.1115, .0228) if transfer == 7 else (
        (4.5, 1.099296826809442, .018053968510807) if transfer in (14, 15) else (4.5, 1.099, .018))
    return x*slope if x < beta else alpha*x**.45-(alpha-1)


def graded(rgb, source, target, peak=1000., mode=0, compress=False):
    light = [test_color.decode(v, source[1]) for v in rgb]
    xyz = test_color.rgb_to_xyz(test_color.PRIMARIES[target[0]])
    if source[0] != target[0]:
        m = test_color.multiply(test_color.inverse(xyz), test_color.rgb_to_xyz(test_color.PRIMARIES[source[0]]))
        light = [sum(a*b for a, b in zip(row, light)) for row in m]
    luma = lambda v: sum(a*b for a, b in zip(xyz[1], v))
    if source[1] == 18:
        gain = 10*max(luma(light), 0.)**.2
        light = [v*gain for v in light]
    if source[1] in (16, 18) and target[1] not in (16, 18):
        y, white = luma(light), peak/100
        if y <= 0:
            light = [0.]*3
        else:
            mapped = (test_quality.luminance(y, peak), min(1., y*(1+y/white**2)/(1+y)), min(1., y/white), min(1., y))[mode]
            light = [v*mapped/y for v in light]
    if compress:
        y = min(max(luma(light), 0.), 1.)
        room = min([1.]+[(1-y)/(v-y) if v > y else y/(y-v) for v in light if v != y])
        light = [y+room*(v-y) for v in light]
    return [encode(v, target[1]) for v in light]


def grading(c):
    rng = random.Random(21)
    size = (40, 30)
    n = size[0]*size[1]
    rgb = [[rng.random() for _ in range(3)] if i % 3 else [(i/n)**3]*3 for i in range(n)]
    codes_in = [[math.floor(v*65535+.5) for v in p] for p in rgb]
    data = words([p[k] for k in (1, 2, 0) for p in codes_in])
    sdr = [((p, t), (q, u)) for p, t, q, u in ((1, 1, 1, 13), (9, 14, 1, 1), (12, 13, 9, 14), (5, 5, 6, 4), (7, 7, 1, 8), (1, 8, 12, 5), (6, 6, 9, 13), (1, 4, 1, 7))]
    cases = [(a, b, 1000., 0, False, ()) for a, b in sdr]+[(a, b, 1000., 0, True, ('--compress',)) for a, b in sdr[1:3]]
    for mode, name in enumerate(('bt2390', 'reinhard', 'linear', 'clip')):
        cases += [((9, 16), (1, 13), 1000., mode, False, ('--tone', name)), ((9, 18), (1, 1), 600., mode, True, ('--tone', name, '--peak', 600, '--compress'))]
    cases += [((9, 16), (1, 1), 4000., 0, False, ('--light', '4000:1000')), ((9, 16), (12, 13), 2000., 0, False, ('--light', '0:2000')), ((9, 16), (1, 16), 0., 0, False, ())]
    for source, target, peak, mode, compress, options in cases:
        got = unwords(c.scale(data, 'gbrp16le', size, 'gbrp16le', size, '--from', f'{source[0]}:{source[1]}:0:0:0', '--to', f'{target[0]}:{target[1]}:0:0:0', *options))
        for i, p in enumerate(codes_in):
            want = graded([v/65535 for v in p], source, target, peak, mode, compress)
            for k, w in zip((2, 0, 1), want):
                # Encoding is steep near black, where one step of the input or
                # the last bits of a sum with cancellation count for more.
                error = abs(got[k*n+i]/65535-clip(w, 0., 1.))
                assert error <= (6e-5 if w > .1 or w <= -1e-3 else 1.2e-3), ('grading', source, target, options, p, k, got[k*n+i]/65535, w)
    return len(cases)


def real(c):
    rng = random.Random(9)
    for a, b, bytes_per_pixel in (('gbrp16le', 'rgb48le', 6), ('gbrap16le', 'rgba64le', 8), ('gbrap16le', 'bgra64le', 8), ('gray16le', 'gray16be', 2),
                                  ('yuv444p16le', 'p416le', 6), ('gbrp16le', 'gbrp16be', 6), ('yuv444p16le', 'yuv444p16be', 6)):
        size = (45, 14)
        data = rng.randbytes(size[0]*size[1]*bytes_per_pixel)
        got = c.scale(data, a, size, b, size)
        assert got == c.convert(data, a, size, b), ('16 bits', a, b)
        assert c.scale(got, b, size, a, size) == data, ('16 bits back', a, b)
    size = (19, 6)
    n = size[0]*size[1]
    floats = struct.pack(f'<{4*n}f', *(rng.uniform(-2, 5) for _ in range(4*n)))
    assert c.scale(c.scale(floats, 'gbrapf32le', size, 'rgbaf32be', size), 'rgbaf32be', size, 'gbrapf32le', size) == floats
    halves = struct.pack(f'<{4*n}e', *(rng.uniform(-2, 5) for _ in range(4*n)))
    assert c.scale(c.scale(halves, 'rgbaf16le', size, 'gbrapf32le', size), 'gbrapf32le', size, 'rgbaf16le', size) == halves
    nan = struct.pack('<4f', math.nan, math.inf, -math.inf, .5)
    assert c.scale(nan, 'grayf32le', (4, 1), 'gray', (4, 1)) == bytes([0, 255, 0, 128])
    for name, source, to, size, new in (('bicubic', (2, 2, 16), (2, 2, 16), (37, 29), (61, 17)), ('lanczos', (2, 1, 14), (1, 1, 16), (33, 40), (12, 50)),
                                        ('area', (1, 1, 16), (2, 2, 10), (64, 48), (23, 9)), ('spline36', (2, 2, 8), (2, 2, 14), (30, 30), (70, 31))):
        planes = picture(size, source, rng, 'noise')
        got = c.scale(pack(planes, source[2]), name_of(source), size, name_of(to), new, '--filter', name, '--threads', 2)
        want = [v for p in yuv_case(source, size, to, new, name, exact=False)(planes) for v in p]
        worst = max(abs(a-b) for a, b in zip(got if to[2] == 8 else unwords(got), want))
        assert worst <= .54, ('real filters', name, worst)
    for w, h, new in ((1, 1, (5, 3)), (2, 3, (9, 8)), (3, 2, (2, 7)), (5, 6, (11, 4)), (6, 5, (3, 13)), (7, 7, (20, 20))):
        for name in ('bilinear', 'bicubic', 'lanczos'):
            planes = [[rng.randrange(65536) for _ in range(w*h)] for _ in range(3)]
            got = unwords(c.scale(pack(planes, 16), 'yuv444p16le', (w, h), 'yuv444p16le', new, '--filter', name))
            want = [v for p in yuv_case((1, 1, 16), (w, h), (1, 1, 16), new, name, exact=False)(planes) for v in p]
            worst = max(abs(a-b) for a, b in zip(got, want))
            assert worst <= .54, ('tiny source', name, (w, h), new, worst)
    # Black and white where the weights change sign give the largest sums.
    size, new = (40, 40), (80, 80)
    white = [255*(((x-20)*(y-20) >= 0) ^ (x+y) % 2) for y in range(40) for x in range(40)]
    want = yuv_case((1, 1, 8), size, (1, 1, 8), new, 'lanczos:8')([white]*3)
    assert c.scale(pack([white]*3, 8), 'yuv444p', size, 'yuv444p', new, '--filter', 'lanczos:8') == pack(want, 8), 'largest sums'
    size = (31, 20)
    n = size[0]*size[1]
    data = [rng.randrange(256) for _ in range(3*n)]
    got = unwords(c.scale(bytes(data), 'yuv444p', size, 'yuv444p12le', size, '--from', '1:1:6:1:1', '--to', '1:1:9:2:1'))
    for i in range(n):
        y, u, v = (data[i]-16)/219, (data[n+i]-128)/224, (data[2*n+i]-128)/224
        r, b = y+1.402*v, y+1.772*u
        g = (y-.299*r-.114*b)/.587
        y = .2627*r+.678*g+.0593*b
        want = (4095*y, 2048+4095*(b-y)/1.8814, 2048+4095*(r-y)/1.4746)
        for k in range(3):
            assert abs(got[k*n+i]-clip(want[k], 0, 4095)) <= .51, ('new matrix', i, k)
    # Averaging black and white in light gives half the light, not half the code.
    size, new = (48, 32), (24, 16)
    codes_in = [65535*((x+y) % 2) for y in range(32) for x in range(48)]
    mean = unwords(c.scale(words(codes_in*3), 'gbrp16le', size, 'gbrp16le', new, '--linear', '--filter', 'area', '--from', '1:13:0:0:0'))
    assert all(abs(v-65535*encode(.5, 13)) <= 2 for v in mean), mean[:4]
    rows = [[rng.randrange(65536) for _ in range(48*32)] for _ in range(3)]
    got = unwords(c.scale(words(rows[0]+rows[1]+rows[2]), 'gbrp16le', size, 'gbrp16le', (30, 41), '--linear', '--filter', 'lanczos', '--from', '1:1:0:0:0', '--threads', 3))
    h, v = axis(48, 30, 1, 1, 1, 1, False, 'lanczos', 1., False), axis(32, 41, 1, 1, 1, 1, True, 'lanczos', 1., False)
    want = []
    for r in rows:
        light = [test_color.decode(x/65535, 1) for x in r]
        across = [[sum(light[y*48+k]*w for k, w in t) for t in h] for y in range(32)]
        want += [clip(65535*encode(sum(across[k][x]*w for k, w in t), 1), 0, 65535) for t in v for x in range(30)]
    assert max(abs(a-b) for a, b in zip(got, want)) <= 4, 'linear light'
    size, new = (64, 48), (38, 22)
    for name in ('yuv420p10le', 'p010le'):
        for y, u, v in ((500, 512, 512), (700, 400, 600), (300, 600, 450), (64, 512, 512)):
            shift = 6 if name == 'p010le' else 0
            chroma = [u << shift, v << shift]*768 if shift else [u]*768+[v]*768
            data = words([y << shift]*(64*48)+chroma)
            got = c.scale(data, name, size, 'yuv420p', new, '--from', '9:16:9:1:3', '--to', '1:1:1:1:1')
            l, b, r = (y-64)/876, (u-512)/896, (v-512)/896
            red, blue = l+1.4746*r, l+1.8814*b
            rgb = graded([red, (l-.2627*red-.0593*blue)/.678, blue], (9, 16), (1, 1))
            l = .2126*rgb[0]+.7152*rgb[1]+.0722*rgb[2]
            want = (16+219*l, 128+224*(rgb[2]-l)/1.8556, 128+224*(rgb[0]-l)/1.5748)
            for part, w in zip((got[:836], got[836:836+209], got[836+209:]), want):
                assert max(abs(p-clip(w, 0, 255)) for p in part) <= .6, ('HDR to SDR', name, (y, u, v), set(part), w)
    data = rng.randbytes(64*48*3)
    data = words([w & 1023 for w in unwords(data)])
    assert c.scale(data, 'yuv420p10le', size, 'yuv420p10le', size, '--from', '9:16:9:1:1') == data
    for before, after in (('1:1:1:1:1', '9:16:9:1:1'), ('9:16:9:1:1', '9:18:9:1:1'), ('9:16:9:1:1', '3:1:9:1:1'), ('1:9:1:1:1', '1:1:1:1:1')):
        c.scale(data, 'yuv420p10le', size, 'yuv420p10le', new, '--from', before, '--to', after, status=UNSUPPORTED)
    c.scale(data, 'yuv420p10le', size, 'yuv420p', new, '--from', '9:16:9:1:1', '--to', '1:1:1:1:1', '--peak', 50, status=INVALID_INPUT)


def shared_words(c):
    """Formats that FFmpeg expands by repeating bits instead of scaling."""
    size = (64, 33)
    data = random.Random(8).randbytes(2*size[0]*size[1])
    words = [v for v, in struct.iter_unpack('<H', data)]
    for name, shifts, depths, swapped in (('rgb565', (11, 5, 0), (5, 6, 5), 'bgr565'), ('rgb555', (10, 5, 0), (5, 5, 5), 'bgr555'),
                                          ('rgb444', (8, 4, 0), (4, 4, 4), 'bgr444')):
        parts = [[v >> s & (1 << d)-1 for v in words] for s, d in zip(shifts, depths)]
        want = [bytes(math.floor(v*255/((1 << d)-1)+.5) for v in p) for p, d in zip(parts, depths)]
        assert c.scale(data, name+'le', size, 'gbrp', size) == want[1]+want[2]+want[0], name
        used = sum(depths)
        rest = 0xffff << used & 0xffff
        assert c.scale(want[1]+want[2]+want[0], 'gbrp', size, name+'le', size) == struct.pack(f'<{len(words)}H', *(v | rest for v in words)), name
        big = c.scale(data, name+'le', size, swapped+'be', size)
        flipped = struct.pack(f'>{len(words)}H', *(rest | b << shifts[0] | g << shifts[1] | r for r, g, b in zip(*parts)))
        assert big == flipped, swapped


def rest(c):
    size = (64, 64)
    flat = bytes([77])*(64*64)+bytes([128])*(64*32)
    assert c.scale(flat, 'yuv420p', size, 'yuv420p', size, '--dither') == flat
    deep = struct.pack('<6144H', *([301]*4096+[512]*2048))
    low = c.scale(deep, 'yuv420p10le', size, 'yuv420p', size, '--dither')
    assert sum(low[:4096]) == 4096*301//4 and set(low[4096:]) == {128}
    gray = c.scale(bytes(range(256))*16, 'gray', size, 'bgra', size)
    assert all(gray[i:i+4] == bytes([i//4 % 256]*3+[255]) for i in range(0, len(gray), 4))
    assert c.scale(bytes([0, 128, 255, 77])*4096, 'rgba', size, 'rgba', (31, 90)) == bytes([0, 128, 255, 77])*31*90
    assert set(c.scale(flat, 'yuv420p', size, 'gray', (9, 9), '--from', '1:1:1:2:1')) == {77}
    for options, status in (
        (('--filter', 'cubic:300:0'), INVALID_INPUT),
        (('--filter', 'lanczos:9'), INVALID_INPUT),
        (('--threads', 9), INVALID_INPUT),
        (('--threads', 0), INVALID_INPUT),
        (('--from', '1:1:0:1:1'), UNSUPPORTED),
        (('--from', '1:1:1:1:7'), INVALID_INPUT),
    ):
        c.scale(flat, 'yuv420p', size, 'yuv420p', (32, 32), *options, status=status)
    c.scale(flat, 'yuv420p', size, 'yuv420p', (16385, 32), status=INVALID_INPUT)
    c.scale(flat, 'yuv420p', size, 'rgb24', (32, 32), '--from', '1:1:10:1:1', status=UNSUPPORTED)
    c.scale(flat[:-1], 'yuv420p', size, 'yuv420p', (32, 32), status=INVALID_INPUT)


def threads(c):
    size = (641, 721)
    data = random.Random(3).randbytes(RAW['yuv420p'](*size))
    for target, new in (('yuv420p', (320, 1080)), ('bgra', (900, 500)), ('nv12', (641, 721)), ('uyvy422', (501, 333)), ('yuv420p16le', (400, 600)), ('p010le', (500, 700))):
        light = ['--linear', '--to', '9:13:9:1:3'] if target == 'p010le' else []
        results = {hashlib.sha256(c.scale(data, 'yuv420p', size, target, new, '--threads', n, *light)).hexdigest() for n in (1, 2, 3, 4, 8)}
        assert len(results) == 1, ('threads', target, new)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--tool', required=True, help='scale_video program')
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--jobs', type=int, default=min(4, os.cpu_count() or 1))
    args = parser.parse_args()
    rng = random.Random(1)
    kinds = [(x, y, d) for x, y in ((2, 2), (2, 1), (1, 2), (1, 1), (4, 1), (4, 4)) for d in (8, 9, 10, 12)]
    sizes = [((48, 32), (24, 16)), ((24, 16), (48, 32)), ((37, 29), (37, 29)), ((37, 29), (61, 17)), ((33, 21), (13, 50)), ((1, 1), (7, 5)),
             ((7, 5), (1, 1)), ((3, 40), (40, 3)), ((90, 70), (11, 9)), ((2, 2), (3, 3)), ((40, 30), (39, 31))]
    cases = []
    for name in FILTERS:
        for size, new in sizes:
            source = rng.choice(kinds)
            to = source if rng.random() < .4 else rng.choice(kinds)
            sites = (1, 1) if rng.random() < .5 else (rng.randint(1, 6), rng.randint(1, 6))
            cases.append((len(cases), source, size, to, new, name, (rng.random() < .3, rng.random() < .3), sites, rng.random() < .2,
                          rng.choice(('noise', 'extremes', 'ramp'))))
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(args.jobs) as pool:
        c = Checks(str(Path(args.tool).resolve()), args.ffmpeg, Path(folder))
        work = [pool.submit(c.exact, *case) for case in cases]
        packs = [pool.submit(c.repack, a, b, size, i) for i, (a, b) in enumerate(REPACK) for size in ((64, 34), (47, 21))]
        others = [pool.submit(f, c) for f in (matrices, shared_words, rest, threads, real, grading)]
        worst = max(w.result() for w in work)
        for job in packs+others:
            job.result()
    print(f'{len(cases)} scaled pictures match the integer rules, at most {worst:.3f} codes from real arithmetic; '
          f'{len(packs)} repacked pictures match FFmpeg')


if __name__ == '__main__':
    main()
