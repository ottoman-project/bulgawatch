#!/usr/bin/env python3
"""Exercise the real Yugo .cube reader at O0/O2 and player CLI rejection paths."""
import argparse
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def run(command):
    return subprocess.run(list(map(str, command)), capture_output=True, text=True, timeout=20,
                          env={k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')})


def cube(n=2):
    return f'LUT_3D_SIZE {n}\n' + ''.join(f'{r/(n-1):.9g} {g/(n-1):.9g} {b/(n-1):.9g}\n'
        for b in range(n) for g in range(n) for r in range(n))


def f32(value):
    return struct.unpack('f', struct.pack('f', value))[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', action='append', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bulga-lut-') as directory:
        path = Path(directory) / 'grade.cube'
        valid = [cube(), cube(3), cube(17), cube(65),
                 '\ufeff# comment\r\nTITLE "A # quoted title" # trailing\r\n' + cube().replace('\n', '\r\n'),
                 '  # leading space\nDOMAIN_MAX 2 3 4\nDOMAIN_MIN -1 -2 -3\nTITLE "title"\n' + cube().replace(' ', '\t'),
                 cube().replace('0 0 0', '+0.0 -0e+0 .0 # row comment'), cube().rstrip(),
                 cube().replace('\n', '\r')]
        bad = [('', 1), ('LUT_1D_SIZE 2\n0 0 0\n1 1 1\n', 1),
               (cube().replace('SIZE 2', 'SIZE 1'), 1), (cube().replace('SIZE 2', 'SIZE 66'), 1),
               (cube().replace('SIZE 2', 'SIZE 2.0'), 1), (cube().replace('SIZE 2', 'SIZE 2e0'), 1),
               ('LUT_3D_SIZE 2\n' + cube(), 2), (cube()+'0 0 0\n', 10),
               ('\n'.join(cube().splitlines()[:-1]), 9), (cube()+'TITLE "late"\n', 10),
               ('TITLE unquoted\n'+cube(), 1), ('TITLE "unterminated\n'+cube(), 1),
               ('TITLE "okay" garbage\n'+cube(), 1), ('TITLE "a"\nTITLE "b"\n'+cube(), 2),
               ('DOMAIN_MIN 0 0 0\nDOMAIN_MIN 0 0 0\n'+cube(), 2),
               ('DOMAIN_MAX 0 1 1\n'+cube(), 11), ('DOMAIN_MAX -1 1 1\n'+cube(), 11),
               ('DOMAIN_MAX 1e-44 1 1\n'+cube(), 11), ('DOMAIN_MIN 0 0\n'+cube(), 1),
               ('LUT_3D_INPUT_RANGE 0 1\n'+cube(), 1), (cube().replace('0 0 0', 'nan 0 0'), 2),
               (cube().replace('0 0 0', '1e999 0 0'), 2), (cube().replace('0 0 0', '1e38 0 0'), 2),
               (cube().replace('0 0 0', '0 0 0 0'), 2), (cube().replace('0 0 0', '0 0'), 2),
               ('#'+ 'x'*1024+'\n'+cube(), 1), ('# NUL\0\n'+cube(), 1), (cube().replace('0 0 0','garbage 0 0'),2)]
        for binary in args.binary:
            for text in valid:
                path.write_bytes(text.encode())
                result = run([binary, path]); assert result.returncode == 0, (text[:80], result.stdout, result.stderr)
                values = list(map(float, result.stdout.splitlines())); n = int(values[0]); count = int(values[7])
                assert count == n**3*4
                assert values[1:7] == ([-1,-2,-3,2,3,4] if 'DOMAIN_MAX' in text else [0,0,0,1,1,1])
                expected = []
                for b in range(n):
                    for g in range(n):
                        for r in range(n):
                            if len(expected) < 256: expected.extend([f32(float(f'{x/(n-1):.9g}')) for x in (r,g,b)]+[1])
                assert len(values[8:-3]) == min(count,256)
                for actual, ref in zip(values[8:-3], expected): assert math.isclose(actual, ref, abs_tol=1e-7), (actual,ref)
                assert values[-3:] == [1,1,1]
            for text, line in bad:
                path.write_bytes(text.encode()); result = run([binary,path])
                assert result.returncode == 1 and result.stdout.startswith(f'{line}\n'), (text[:100], line, result)
            path.write_bytes(b' '*(33554432+1)); result = run([binary,path]); assert result.returncode == 1 and '32 MiB' in result.stdout
            result=run([binary,Path(directory)/'missing']); assert result.returncode==1 and 'open LUT' in result.stdout
            print(f'PASS {Path(binary).name}: {len(valid)} valid and {len(bad)+2} rejected files')
        for options in [ ['--lut-strength','0.5'], ['--lut-space','linear'], ['--lut','x','--lut','y'],
                         ['--lut','x','--lut-strength','-1'], ['--lut','x','--lut-strength','nan'],
                         ['--lut','x','--lut-strength','1.01'], ['--lut','x','--lut-space','log'],
                         ['--lut','x','--lut-strength','1','--lut-strength','0'],
                         ['--lut','x','--lut-space','srgb','--lut-space','linear'],
                         ['--lut','x','--audio-only'], ['--lut','x','--probe'], ['--lut','x','--list-tracks'] ]:
            result=run([args.player,*options,'unused.mkv']); assert result.returncode==2, (options,result)
        assert '--lut FILE.cube' in run([args.player,'--help']).stdout
        print('PASS LUT CLI validation')


if __name__ == '__main__':
    main()
