#!/usr/bin/env python3
"""Compare production Yugo GPU Lanczos3 passes with a double-precision 2D oracle.

Run with --native from a working Metal session to check the same fixtures on GPU.
Input values are exactly representable in f16. The 0.002 absolute error bound
allows the signed RGBA16F intermediate; the reference never quantizes or clamps.
"""
import argparse
import math
from pathlib import Path
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program


def weights(source_size, target_size):
    ratio = source_size / target_size
    radius = 3 * max(1.0, ratio)
    matrix = []
    for output in range(target_size):
        row = [0.0] * source_size
        for sample in range(-math.ceil(radius), source_size + math.ceil(radius)):
            distance = ((sample + 0.5) / ratio - (output + 0.5)) / max(1.0, 1 / ratio)
            if abs(distance) >= 3:
                continue
            def sinc(x):
                return 1.0 if abs(x) < 1e-14 else math.sin(math.pi * x) / (math.pi * x)
            row[min(max(sample, 0), source_size - 1)] += sinc(distance) * sinc(distance / 3)
        total = math.fsum(row)
        matrix.append([weight / total for weight in row])
    return matrix


def reference(source, width, height, out_width, out_height):
    x_weights = weights(width, out_width)
    y_weights = weights(height, out_height)
    return [tuple(math.fsum(source[y * width + x][channel] * wx * wy
                          for y, wy in enumerate(y_weights[oy])
                          for x, wx in enumerate(x_weights[ox]))
                  for channel in range(4))
            for oy in range(out_height) for ox in range(out_width)]


def pixel(x, y, width, height, pattern):
    if pattern == "flat":
        return (0.25, 0.5, 0.75, 1.0)
    if pattern == "impulse":
        return (float(x == width // 2 and y == height // 2), float(x == 0), float(y == height - 1), 1.0)
    if pattern == "checker":
        return (float((x + y) % 2), float(x % 2), float(y % 2), 1.0)
    if pattern == "edge":
        return (float(x >= width // 2), float(y >= height // 2), float(x + y >= (width + height) // 2), 1.0)
    return ((x % 9) / 8, (y % 9) / 8, ((x * 3 + y * 7) % 17) / 16, 1.0)


def literal(values):
    return "[" + ",\n".join("[" + ", ".join(repr(v) for v in row) + "]" for row in values) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True)
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    compiler = str(Path(args.compiler).resolve())
    root = Path(__file__).resolve().parent.parent
    code = legacy_shader_program(root, 'scaling_gpu')
    cases = [
        ("identity", 7, 5, 7, 5, "ramp"),
        ("flat_up", 3, 2, 8, 7, "flat"),
        ("flat_down", 13, 11, 4, 3, "flat"),
        ("single_pixel", 1, 1, 7, 3, "flat"),
        ("impulse_up", 5, 3, 11, 8, "impulse"),
        ("edge_up", 6, 4, 13, 9, "edge"),
        ("checker_down", 31, 23, 5, 4, "checker"),
        ("mixed_axes", 17, 3, 5, 9, "ramp"),
        ("single_column", 1, 9, 4, 2, "ramp"),
        ("collapse", 19, 7, 1, 1, "checker"),
    ]
    for name, w, h, ow, oh, pattern in cases:
        source = [pixel(x, y, w, h, pattern) for y in range(h) for x in range(w)]
        expected = reference(source, w, h, ow, oh)
        if name == "edge_up":
            assert min(p[0] for p in expected) < -0.05 and max(p[0] for p in expected) > 1.05
        if name == "checker_down":
            assert abs(expected[2 * ow + 2][0] - 0.5) < 0.002
        code += f'''\n@test
func lanczos_{name}() {{
    let source: [simd.Vector<f32, 4>; {len(source)}] = {literal(source)}
    let expected: [simd.Vector<f32, 4>; {len(expected)}] = {literal(expected)}
    switch scaling_oracle_probe({w}, {h}, {ow}, {oh}, core.read_span(source), core.read_span(expected)) {{
    case .ok(let passed): assert(passed)
    case .err(_): assert(false)
    }}
}}
'''
    with tempfile.TemporaryDirectory(prefix="bulgawatch-scaling-") as directory:
        program = Path(directory) / "scaling.yugo"
        program.write_text(code)
        mode = ["--gpu-library=source"] if args.native else ["--interpret", "--test-steps=100000000"]
        subprocess.run([compiler, "--validation-cache=off", "--test", *mode, str(program)], check=True, timeout=180)
    print(f"PASS {len(cases)} Lanczos3 image cases; absolute linear-channel error <= 0.002")


if __name__ == "__main__":
    main()
