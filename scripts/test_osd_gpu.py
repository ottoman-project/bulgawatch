#!/usr/bin/env python3
"""Pixel oracle for production OSD primitives and text in full-window linear composition."""
import argparse
import math
from pathlib import Path
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program
from test_output import decode, half, literal, reference


def source(video, opacity):
    pixels = [[.25, .0625, .75, 1.] if video and 4 <= x < 28 and 6 <= y < 18 else [0., 0., 0., 1.]
              for y in range(24) for x in range(32)]

    def blend(x, y, color, coverage):
        alpha = (1 - (color & 255) / 255) * coverage * opacity
        old = pixels[y * 32 + x]
        ink = [decode((color >> shift & 255) / 255) for shift in (24, 16, 8)]
        pixels[y * 32 + x] = [half(ink[c] * alpha + old[c] * (1 - alpha)) for c in range(3)] + [1.]

    for left, top, width, height, radius, kind, color in (
        (1, 18, 30, 5, 2, 0, 0x20304040), (2, 1, 8, 6, 0, 1, 0xffffff00),
        (20, 1, 6, 6, 0, 2, 0x43b6ff00), (10, 2, 6, 5, 0, 3, 0xff908000),
        (0, 8, 32, 8, 0, 4, 0x00000033)):
        for y in range(height):
            for x in range(width):
                u, v = (x + .5) / width, (y + .5) / height
                if kind == 4:
                    ramp = v*v * (3 - 2*v)
                    blend(left+x, top+y, color, ramp * (2 - ramp))
                    continue
                if kind == 2:
                    distance = (math.hypot(2*u - 1, 2*v - 1) - 1) * min(width, height) / 2
                elif kind in (1, 3):
                    distance = ((u if kind == 1 else 1-u) + abs(2*v - 1) - 1) * min(width, height) / 2
                else:
                    dx, dy = abs(x + .5 - width/2) - width/2 + radius, abs(y + .5 - height/2) - height/2 + radius
                    distance = math.hypot(max(dx, 0), max(dy, 0)) + min(max(dx, dy), 0) - radius
                blend(left+x, top+y, color, min(1, max(0, .5-distance)))
    for y in range(2):
        for x in range(8):
            blend(8+x, 20+y, 0xffffff20, (0, 128, 255)[(y*8+x) % 3] / 255)
    return pixels


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', required=True)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    code = legacy_shader_program(root, 'output_gpu', 'osd_gpu')
    for video in (False, True):
        for opacity in (0., .5, 1.):
            for ordered in (0, 1):
                key = f'{int(video)}_{int(opacity*2)}_{ordered}'
                low, high = reference(source(video, opacity), 32, ordered, tolerance=1)
                code += f'''
func low_osd_{key}() -> [simd.Vector<u8, 4>; 768] {{ return {literal(low)} }}
func high_osd_{key}() -> [simd.Vector<u8, 4>; 768] {{ return {literal(high)} }}
@test func osd_{key}() {{
    let low = low_osd_{key}(); let high = high_osd_{key}()
    switch osd_oracle({str(video).lower()}, {opacity}, {ordered}, core.read_span(low), core.read_span(high)) {{
    case .ok(let passed): assert(passed)
    case .err(_): assert(false)
    }}
}}
'''
    with tempfile.TemporaryDirectory(prefix='bulgawatch-osd-gpu-') as directory:
        program = Path(directory) / 'osd_gpu.yugo'
        program.write_text(code)
        subprocess.run([str(Path(args.compiler).resolve()), '--validation-cache=off', '--test', '--interpret',
                        '--test-steps=100000000', str(program)], check=True, timeout=180)
    print('PASS 12 OSD GPU cases: startup/letterbox, 5 shapes, text masks, opacity, dithering')


if __name__ == '__main__':
    main()
