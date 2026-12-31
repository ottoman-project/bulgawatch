#!/usr/bin/env python3
"""Check production sRGB output/dithering and linear subtitle composition.

The reference uses double-precision sRGB and a recursively expanded Bayer matrix.
Direct cases allow uncertainty only within 0.0002 of an 8-bit rounding boundary.
Composition cases allow one code for half-float rounding through multiple passes.
"""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program


def half(value):
    return struct.unpack("e", struct.pack("e", value))[0]


def encode(value):
    value = min(max(value, 0.0), 1.0)
    return 12.92 * value if value <= .0031308 else 1.055 * value ** (1 / 2.4) - .055


def decode(value):
    return value / 12.92 if value <= .04045 else ((value + .055) / 1.055) ** 2.4


def bayer():
    matrix = [[0]]
    for _ in range(3):
        size = len(matrix)
        matrix = [[4 * matrix[y % size][x % size] + ((0, 2), (3, 1))[y // size][x // size]
                   for x in range(size * 2)] for y in range(size * 2)]
    assert sorted(v for row in matrix for v in row) == list(range(64))
    return matrix


BAYER = bayer()


def reference(source, width, ordered, tolerance=0):
    low, high = [], []
    for i, rgb in enumerate(source):
        threshold = (BAYER[(i // width) % 8][(i % width) % 8] + .5) / 64 if ordered else .5
        code = [encode(rgb[c]) * 255 + threshold for c in (2, 1, 0)]
        low.append([max(0, math.floor(v - .0002) - tolerance) for v in code] + [255])
        high.append([min(255, math.floor(v + .0002) + tolerance) for v in code] + [255])
    return low, high


def literal(rows):
    return "[" + ",\n".join("[" + ", ".join(repr(v) for v in row) + "]" for row in rows) + "]"


def composition_reference():
    result = [[.25, .0625, .75, 1.] for _ in range(128)]
    for left, top, width, height, color in ((1, 1, 12, 6, 0xe0604080), (6, 2, 8, 4, 0x20c0ff40)):
        ink = [decode((color >> shift & 255) / 255) for shift in (24, 16, 8)]
        for y in range(height):
            for x in range(width):
                alpha = (1 - (color & 255) / 255) * (0, 128, 255)[(x + y) % 3] / 255
                i = (top + y) * 16 + left + x
                result[i] = [ink[c] * alpha + result[i][c] * (1 - alpha) for c in range(3)] + [1.]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    code = legacy_shader_program(root, 'output_gpu')
    cases = [
        ("black", 8, 8, lambda x, y: (-.5, 0., -1., 0.)),
        ("white", 8, 8, lambda x, y: (1., 2., 4., .5)),
        ("flat_gray", 16, 16, lambda x, y: (decode(82.23 / 255),) * 3 + (1.,)),
        ("dark_gray", 8, 8, lambda x, y: (decode(2.3 / 255),) * 3 + (1.,)),
        ("odd_ramp", 17, 9, lambda x, y: (decode((x + .2) / 18), decode((y + .3) / 10), decode(((x * 7 + y * 5) % 31 + .4) / 32), 1.)),
        ("single_pixel", 1, 1, lambda x, y: (.0031308, .18, .75, .25)),
        ("single_column", 1, 9, lambda x, y: (.0004 * y, .1 * y, .03 * y, 1.)),
        ("single_row", 17, 1, lambda x, y: (.0625 * x, .0002 * x, 1. - .0625 * x, 1.)),
        ("transfer_boundary", 8, 8, lambda x, y: ((.0031308 + (x - 4) * .000002), .5, .04045, 1.)),
    ]
    count = 0
    for name, width, height, pattern in cases:
        source = [tuple(half(c) for c in pattern(x, y)) for y in range(height) for x in range(width)]
        for ordered in (0, 1):
            low, high = reference(source, width, ordered)
            if name.endswith("gray"):
                codes = [p[0] for p in low]
                if ordered:
                    assert len(set(codes)) == 2
                    target = encode(source[0][0]) * 255
                    assert abs(sum(codes) / len(codes) - target) <= 1 / 128 + .0002
                else:
                    assert len(set(codes)) == 1
            # Separate constructors keep large literals within the compiler's borrow-analysis budget.
            key = f"{name}_{ordered}"
            code += f"""\nfunc source_{key}() -> [simd.Vector<f32, 4>; {len(source)}] {{ return {literal(source)} }}
func low_{key}() -> [simd.Vector<u8, 4>; {len(low)}] {{ return {literal(low)} }}
func high_{key}() -> [simd.Vector<u8, 4>; {len(high)}] {{ return {literal(high)} }}
@test func output_{key}() {{
    let source = source_{key}()
    let low = low_{key}()
    let high = high_{key}()
    switch output_oracle_probe({width}, {height}, core.read_span(source), {ordered}, core.read_span(low), core.read_span(high)) {{
    case .ok(let passed): assert(passed)
    case .err(_): assert(false)
    }}
}}
"""
            count += 1
    for lanczos in (False, True):
        for ordered in (0, 1):
            low, high = reference(composition_reference(), 16, ordered, tolerance=1)
            key = f"composed_{int(lanczos)}_{ordered}"
            code += f"""\nfunc low_{key}() -> [simd.Vector<u8, 4>; 128] {{ return {literal(low)} }}
func high_{key}() -> [simd.Vector<u8, 4>; 128] {{ return {literal(high)} }}
@test func {key}() {{
    let low = low_{key}()
    let high = high_{key}()
    switch composition_oracle_probe({str(lanczos).lower()}, {ordered}, core.read_span(low), core.read_span(high)) {{
    case .ok(let passed): assert(passed)
    case .err(_): assert(false)
    }}
}}
"""
            count += 1
    with tempfile.TemporaryDirectory(prefix="bulgawatch-output-") as directory:
        program = Path(directory) / "output.yugo"
        program.write_text(code)
        mode = ["--gpu-library=source"] if args.native else ["--interpret", "--test-steps=100000000"]
        subprocess.run([str(Path(args.compiler).resolve()), "--validation-cache=off", "--test", *mode, str(program)],
                       check=True, timeout=180)
    print(f"PASS {count} output cases: 18 quantization images and 4 scaling/subtitle composition cases")


if __name__ == "__main__":
    main()
