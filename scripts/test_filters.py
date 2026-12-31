#!/usr/bin/env python3
"""Production Yugo coefficient planner + GPU filter versus independent f64 matrices."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program
from test_scaling import weights, pixel, literal


def half(v):
    return struct.unpack('e', struct.pack('e', v))[0]


def axis(source, w, h, target, horizontal, area, antiring):
    size = w if horizontal else h
    if area:
        matrix = [[max(0., min((i+1)*size/target, j+1) - max(i*size/target, j))/(size/target)
                   for j in range(size)] for i in range(target)]
    else:
        matrix = weights(size, target)
    out = []
    ow, oh = (target, h) if horizontal else (w, target)
    for y in range(oh):
        for x in range(ow):
            p = x if horizontal else y
            line = [source[y*w+j] if horizontal else source[j*w+x] for j in range(size)]
            result = [math.fsum(v[c]*a for v, a in zip(line, matrix[p])) for c in range(4)]
            if antiring and not area and target > size:
                center = (p+.5)*size/target-.5
                a, b = [line[min(size-1, max(0, math.floor(center)+j))] for j in (0, 1)]
                result[:3] = [v+antiring*(min(max(a[c], b[c]), max(min(a[c], b[c]), v))-v) for c, v in enumerate(result[:3])]
            out.append(tuple(half(v) for v in result))
    return out, ow, oh


def reference(source, w, h, ow, oh, staged, antiring):
    if staged:
        while w > ow*2:
            source, w, h = axis(source, w, h, (w+1)//2, True, True, 0)
        while h > oh*2:
            source, w, h = axis(source, w, h, (h+1)//2, False, True, 0)
    source, w, h = axis(source, w, h, ow, True, False, antiring)
    return axis(source, w, h, oh, False, False, antiring)[0]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--compiler', required=True); ap.add_argument('--modules', required=True)
    ap.add_argument('--native', action='store_true')
    args = ap.parse_args(); root = Path(__file__).resolve().parent.parent
    code = legacy_shader_program(root, 'filter_gpu')
    cases = [('identity',7,5,7,5,'ramp'), ('flat',13,11,4,3,'flat'), ('one',1,1,7,3,'flat'),
             ('double',5,3,10,6,'edge'), ('half',10,6,5,3,'impulse'), ('single',1,2,2,1,'ramp'),
             ('half-double',8,5,4,10,'ramp'), ('mixed-tables',7,4,5,8,'impulse'), ('staged-half',12,8,3,2,'checker'),
             ('impulse',5,3,11,8,'impulse'), ('edge',6,4,13,9,'edge'), ('shrink',31,23,3,2,'checker'),
             ('mixed',17,3,3,9,'ramp'), ('horizontal',7,5,13,5,'edge'),
             ('vertical',7,9,7,3,'ramp'), ('column',1,9,4,2,'ramp'), ('collapse',19,7,1,1,'checker')]
    count = 0
    for name,w,h,ow,oh,pattern in cases:
        for staged, ar in [(False,0.), (True,0.), (True,.5), (True,1.)]:
            source = [tuple(half(v) for v in pixel(x,y,w,h,pattern)) for y in range(h) for x in range(w)]
            expected = reference(source,w,h,ow,oh,staged,ar)
            if name == 'edge' and ar == 1: assert all(0 <= v <= 1 for p in expected for v in p)
            code += f'''\n@test func filter_case_{count}() {{ unsafe {{
                let source: [simd.Vector<f32,4>; {len(source)}] = {literal(source)}
                let expected: [simd.Vector<f32,4>; {len(expected)}] = {literal(expected)}
                switch filter_probe({w},{h},{ow},{oh},{str(staged).lower()},{ar},core.read_span(source),core.read_span(expected)) {{
                case .ok(let ok): assert(ok); case .err(_): assert(false) }}
            }} }}\n'''
            count += 1
    with tempfile.TemporaryDirectory(prefix='bulga-filters-') as d:
        path = Path(d)/'filters.yugo'; path.write_text(code)
        mode = ['--gpu-library=source'] if args.native else ['--interpret', '--test-steps=300000000']
        subprocess.run([str(Path(args.compiler).resolve()), '--validation-cache=off', '-I', str(Path(args.modules).resolve()),
                        '-I', str(root/'src/rendering'), '-I', str(root/'src'), '--test', *mode, str(path)], check=True, timeout=240)
    print(f'PASS {count} production-planned filter images, error <= 0.002')
if __name__ == '__main__': main()
