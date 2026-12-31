#!/usr/bin/env python3
"""Check Yugo color conversion against chromaticities and a binary64 image oracle.

Reference chromaticities/matrix coefficients: FFmpeg libavutil/csp.c (ITU/SMPTE).
https://ffmpeg.org/doxygen/trunk/csp_8c_source.html
BT.2020 continuous transfer curve: ITU-R BT.2020-2, Table 4.
GPU cases include the production RGBA16F intermediate. --native runs on Metal.
"""
import argparse
import math
from pathlib import Path
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program
from test_quality import deband

PRIMARIES = {
    1: ((.640, .330), (.300, .600), (.150, .060)),
    5: ((.640, .330), (.290, .600), (.150, .060)),
    6: ((.630, .340), (.310, .595), (.155, .070)),
    7: ((.630, .340), (.310, .595), (.155, .070)),
    9: ((.708, .292), (.170, .797), (.131, .046)),
    12: ((.680, .320), (.265, .690), (.150, .060)),
}
COEFFICIENTS = {1: (.2126, .0722), 5: (.299, .114), 6: (.299, .114), 7: (.212, .087), 9: (.2627, .0593)}
TRANSFERS = (1, 4, 5, 6, 7, 8, 13, 14, 15, 16, 18)


def inverse(a):
    a = [list(row) + [float(i == j) for j in range(3)] for i, row in enumerate(a)]
    for col in range(3):
        pivot = max(range(col, 3), key=lambda row: abs(a[row][col]))
        a[col], a[pivot] = a[pivot], a[col]
        scale = a[col][col]
        a[col] = [v / scale for v in a[col]]
        for row in range(3):
            if row != col:
                scale = a[row][col]
                a[row] = [v - scale * w for v, w in zip(a[row], a[col])]
    return [row[3:] for row in a]


def multiply(a, b):
    return [[math.fsum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def rgb_to_xyz(primaries):
    basis = [[x / y for x, y in primaries], [1.] * 3, [(1 - x - y) / y for x, y in primaries]]
    white = [[.3127 / .3290], [1.], [(1 - .3127 - .3290) / .3290]]
    scales = multiply(inverse(basis), white)
    return [[basis[row][col] * scales[col][0] for col in range(3)] for row in range(3)]


def conversion(code):
    return multiply(inverse(rgb_to_xyz(PRIMARIES[1])), rgb_to_xyz(PRIMARIES[code]))


def decode(value, transfer):
    x = max(0., value)
    if transfer == 16:
        v = min(x, 1.) ** (1 / 78.84375)
        return 100 * (max(v - .8359375, 0.) / (18.8515625 - 18.6875 * v)) ** (1 / .1593017578125)
    if transfer == 18:
        x = min(x, 1.)
        return x*x/3 if x <= .5 else (math.exp((x-.55991073)/.17883277)+.28466892)/12
    if transfer == 8:
        return x
    if transfer in (4, 5):
        return x ** (2.2 if transfer == 4 else 2.8)
    if transfer == 13:
        return x / 12.92 if x <= .04045 else ((x + .055) / 1.055) ** 2.4
    slope, alpha, beta = (4., 1.1115, .0228) if transfer == 7 else (
        (4.5, 1.099296826809442, .018053968510807) if transfer in (14, 15) else (4.5, 1.099, .018))
    return x / slope if x < slope * beta else ((x + alpha - 1) / alpha) ** (1 / .45)


def sample(plane, width, height, x, y, cubic=False):
    ix, iy = math.floor(x), math.floor(y)
    def at(column, row):
        return plane[min(max(row, 0), height - 1) * width + min(max(column, 0), width - 1)]
    def taps(f):
        if not cubic:
            return ((0, 1 - f), (1, f))
        return ((-1, -.5*f*(1-f)**2), (0, 1-2.5*f*f+1.5*f**3),
                (1, .5*f+2*f*f-1.5*f**3), (2, -.5*f*f*(1-f)))
    return math.fsum(at(ix + dx, iy + dy) * wx * wy
                    for dx, wx in taps(x - ix) for dy, wy in taps(y - iy))


def image_case(primaries, transfer, matrix, full, sx, sy, location, depth=8, big_endian=0, filtered=False, cubic=False):
    w, h = 7, 5
    cw, ch = (w + sx - 1) // sx, (h + sy - 1) // sy
    ox = .5 if sx == 2 and location in (2, 4, 6) else 0.
    oy = (0. if location in (3, 4) else 1. if location in (5, 6) else .5) if sy == 2 else 0.
    multiplier, maximum = 1 << (depth - 8), (1 << depth) - 1
    center = 1 << (depth - 1)
    def pattern(width, height, a, b, c):
        return [(((x * a + row * b + c) % 256) * multiplier + (x * 13 + row * 5) % multiplier)
                for row in range(height) for x in range(width)]
    y = pattern(w, h, 41, 23, 0)
    cb, cr = pattern(cw, ch, 59, 37, 64), pattern(cw, ch, 31, 71, 128)
    if depth > 8:
        y[:7] = [0, 1, maximum, maximum - 1, center, center + 1, center - 1]
    if filtered:
        y = [round(maximum*(.5 + (x//2+row//2)*.0008)) for row in range(h) for x in range(w)]
        cb = [round(maximum*(.5 + (x+row)*.0008)) for row in range(ch) for x in range(cw)]
        cr = list(reversed(cb))
    input_y, input_cb, input_cr = y[:], cb[:], cr[:]
    if filtered:
        y = [v*maximum for v in deband(y,w,h,maximum,1)]
        cb = [v*maximum for v in deband(cb,cw,ch,maximum,2)]
        cr = [v*maximum for v in deband(cr,cw,ch,maximum,3)]
    kr, kb = COEFFICIENTS[matrix]
    offset, scale, chroma = (0., 1 / maximum, 1 / maximum) if full else (16. * multiplier, 1 / (219 * multiplier), 1 / (224 * multiplier))
    rgb_matrix = conversion(primaries)
    expected = []
    for row in range(h):
        for x in range(w):
            luma = (y[row * w + x] - offset) * scale
            blue = (sample(cb, cw, ch, (x - ox) / sx, (row - oy) / sy, cubic) - center) * chroma
            red = (sample(cr, cw, ch, (x - ox) / sx, (row - oy) / sy, cubic) - center) * chroma
            r, b = luma + 2 * (1 - kr) * red, luma + 2 * (1 - kb) * blue
            g = (luma - kr * r - kb * b) / (1 - kr - kb)
            source = [[decode(c, transfer)] for c in (r, g, b)]
            converted = [v[0] for v in multiply(rgb_matrix, source)]
            if transfer == 18:
                luminance = max(0., sum(v*a for v, a in zip(converted, (.2126,.7152,.0722))))
                converted = [v*10*luminance**.2 for v in converted]
            expected.append(converted + [1.])
    params = dict(width=w, height=h, chroma_width=cw, chroma_height=ch, subsample_x=float(sx),
                  subsample_y=float(sy), chroma_origin_x=ox, chroma_origin_y=oy, luma_offset=offset,
                  luma_scale=scale, chroma_scale=chroma, kr=kr, kb=kb, transfer=transfer, primaries=primaries,
                  sample_bytes=1 if depth == 8 else 2, sample_mask=maximum,
                  big_endian=big_endian, chroma_center=float(center), gbr=0)
    def pack(samples):
        if depth == 8:
            return samples
        return list(b''.join((v | ((65535 ^ maximum) if i % 2 else 0)).to_bytes(2, 'big' if big_endian else 'little')
                             for i, v in enumerate(samples)))
    return params, pack(input_y), pack(input_cb), pack(input_cr), expected, input_y


def generate():
    root = Path(__file__).resolve().parent.parent
    code = legacy_shader_program(root, 'source_plane_gpu', 'color_gpu')
    for primaries in PRIMARIES:
        lines = []
        for index, rgb in enumerate(((1., 0., 0.), (0., 1., 0.), (0., 0., 1.), (1., 1., 1.), (.25, .5, .75))):
            expected = multiply(conversion(primaries), [[v] for v in rgb])
            lines.append(f'let p{index} = primaries_to_709([{", ".join(map(repr, rgb))}, 1.0], {primaries})')
            for channel in range(3):
                lines.append(f'assert(core.abs(p{index}[{channel}] - {expected[channel][0]!r}) < 0.000001)')
        code += f'\n@test\nfunc primary_basis_{primaries}() {{\n' + '\n'.join(lines) + '\n}\n'
    values = (-.1, 0., .001, .04044, .04045, .04046, .08099, .081, .08124, .08125, .09119, .0912, .09121, .25, .5, 1., 1.5)
    for trc in TRANSFERS:
        code += f'\n@test\nfunc transfer_curve_{trc}() {{\n'
        for value in values:
            expected = decode(value, trc)
            tolerance = (.0001 if trc == 16 else .00001) * max(1., expected)
            code += f'assert(core.abs(to_linear({value!r}, {trc}) - {expected!r}) < {tolerance!r})\n'
        code += '}\n'
    cases = [(pri, 1, 1, full, 1, 1, 0) for pri in PRIMARIES for full in (False, True)]
    cases += [(1, trc, 1, False, 1, 1, 0) for trc in TRANSFERS if trc != 1]
    cases += [(7, 7, 7, False, 1, 1, 0), (9, 14, 9, False, 1, 1, 0), (9, 15, 9, True, 1, 1, 0), (6, 6, 6, False, 1, 1, 0), (5, 5, 5, True, 1, 1, 0)]
    cases += [(6, 6, 6, False, 2, sy, loc) for sy in (1, 2) for loc in range(7)]
    cases += [(9, 14, 9, full, sx, sy, 6, depth, endian)
              for depth in (9, 10, 12, 14, 16) for endian in (0, 1)
              for sx, sy in ((2, 2), (2, 1), (1, 1)) for full in (False, True)]
    cases += [(9, trc, 9, full, sx, sy, loc, depth, endian)
              for trc in (16, 18) for full in (False, True)
              for sx, sy, loc, depth, endian in ((2,2,1,10,0), (2,1,2,12,1), (1,1,0,16,0))]
    cases += [(9, trc, 9, False, 2, 2, loc, 10, 0, True) for trc in (14,16,18) for loc in (1,2,6)]
    cubic_cases = [(1, 13, 1, False, 2, sy, loc, 10, 1, filtered)
                   for sy in (1, 2) for loc in (1, 2, 6) for filtered in (False, True)]
    for index, case in enumerate(cases + cubic_cases):
        cubic = index >= len(cases)
        params, y, cb, cr, expected, unpacked = image_case(*case, cubic=cubic)
        if case[0] in (9, 12) and case[4] == 1:
            assert any(v < -.01 for pixel in expected for v in pixel[:3])
        code += f'\n@test\nfunc color_image_{index}() {{\n'
        code += 'let p = ColorParameters(' + ', '.join(f'{k}: {v!r}' for k, v in params.items()) + ')\n'
        for name, data in (('y', y), ('cb', cb), ('cr', cr)):
            code += f'let {name}: [u8; {len(data)}] = {data!r}\n'
        code += f'let unpacked: [u32; {len(unpacked)}] = {unpacked!r}\n'
        code += f'let expected: [simd.Vector<f32, 4>; {len(expected)}] = {expected!r}\n'
        filtered = str(len(case) == 10 and case[9]).lower()
        code += 'for mode in [u32(1), u32(3)] {\n' if cubic else 'for mode in [u32(0), u32(2)] {\n'
        code += f'switch color_oracle_probe(p, core.read_span(y), core.read_span(cb), core.read_span(cr), core.read_span(expected), core.read_span(unpacked), {filtered}, mode) {{\n'
        code += '''
case .ok(let passed): assert(passed)
case .err(_): assert(false)
}
}
}
'''
    return code, len(cases) + len(cubic_cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', required=True)
    parser.add_argument('--native', action='store_true')
    args = parser.parse_args()
    compiler = str(Path(args.compiler).resolve())
    code, count = generate()
    with tempfile.TemporaryDirectory(prefix='bulgawatch-color-') as directory:
        program = Path(directory) / 'color.yugo'
        program.write_text(code)
        mode = ['--gpu-library=source'] if args.native else ['--interpret', '--test-steps=100000000']
        subprocess.run([compiler, '--validation-cache=off', '--test', *mode, str(program)], check=True, timeout=180)
    print(f'PASS {count} GPU color images with both sampling paths, 6 primary-basis and 11 transfer-curve cases')


if __name__ == '__main__':
    main()
