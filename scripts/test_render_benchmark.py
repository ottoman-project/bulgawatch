#!/usr/bin/env python3
"""Exercise the actual benchmark driver against unavailable GPU counters."""
import argparse
import re
import subprocess
import tempfile
from pathlib import Path
from test_cube_lut import cube


def fields(line):
    return dict(re.findall(r"([a-z_]+)=([^ ]+)", line))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', required=True)
    args = parser.parse_args()

    def run(*options, code=0):
        result = subprocess.run([args.binary, *options], capture_output=True, text=True, timeout=30)
        assert result.returncode == code, (options, result.returncode, result.stdout, result.stderr)
        return result.stdout

    names = [line.split()[0] for line in run('--list').splitlines()]
    assert len(names) == len(set(names)) == 17
    assert 'Usage:' in run('--help')
    for options in [('--lut',), ('--lut', ''), ('--lut', 'a', '--lut', 'b'), ('--case',), ('--frames',), ('--warmup',), ('--unknown',),
                    ('--case', 'missing'), ('--frames', '0'), ('--warmup', '-1'),
                    ('--frames', '1.5'), ('--frames', '10001'), ('--warmup', '10001'),
                    ('--frames', '999999999999999999999999999999999999'), ('--frames', ''),
                    ('--frames', '1', '--frames', '2'), ('--warmup', '1', '--warmup', '2'),
                    ('--profile', '--profile'), ('--features', '--features'),
                    ('--case', names[0], '--case', names[1]),
                    ('--features', '--case', names[0]), ('--case', names[0], '--features')]:
        output = run(*options, code=2)
        assert 'benchmark-start' not in output
    assert 'Usage:' in run('--frames', '10000', '--warmup', '10000', '--help')

    default = run('--frames', '1', '--warmup', '0')
    assert re.findall(r'^benchmark-start case=(\S+)', default, re.M) == names[:7]
    assert 'gpu-pass' not in default and 'pass-counters' not in default
    selected = run('--case', 'quality-4k', '--frames', '2', '--warmup', '1', '--profile')
    assert re.findall(r'^benchmark-start case=(\S+)', selected, re.M) == ['quality-4k']

    graphs = [[], [], ['bilinear'], ['tone-gamut'], ['tone-gamut'],
              ['filter'] * 4 + ['tone-gamut'], ['filter'] * 2 + ['tone-gamut'],
              [], [], ['tone-gamut'], ['filter'] * 2, ['filter'] * 4,
              ['bilinear'], ['filter'] * 2, ['filter'] * 2, ['tone-gamut'], ['tone-gamut']]
    output = run('--features', '--frames', '2', '--warmup', '1', '--profile')
    blocks = output.split('benchmark-start ')[1:]
    assert len(blocks) == 17
    for index, block in enumerate(blocks):
        lines = block.splitlines()
        assert fields(lines[0])['case'] == names[index]
        assert 'renderer-test-double: no GPU timings or allocations' in block
        assert 'pass-counters supported=false' in block
        assert 'GPU timestamps unavailable' in block
        settings = fields(next(line for line in lines if line.startswith('test-settings')))
        quality = 3 <= index <= 6
        hdr = index in (6, 15, 16)
        deband = quality or index == 7
        blue = quality or index == 8
        assert settings == dict(deband=str(int(deband)), dither='2' if blue else '1',
                                hdr=str(int(hdr)), compress=str(int(quality or index == 9)),
                                transfer='18' if index == 16 else '16' if hdr else '1',
                                primaries='9' if hdr else '1', antiring='0.5' if index == 14 else '0.0')
        stages = (['unpack-y'] if deband else []) + ['unpack-cb', 'unpack-cr']
        stages += (['deband-cb', 'deband-cr', 'deband-color'] if deband else ['color']) + graphs[index]
        stages += ['output-blue' if blue else 'output-ordered']
        records = [fields(line) for line in lines if line.startswith('gpu-pass ')]
        assert [p['stage'] for p in records] == stages, (names[index], records)
        assert all(p['invocations'] == '2' and p['samples'] == '0' and p['missing'] == '2' for p in records)
        stats = fields(next(line for line in lines if line.startswith('renderer-benchmark ')))
        assert stats['samples'] == '0' and int(stats['passes']) == 2 * len(stages)
        assert block.count('gpu_pass_avg_ms=unavailable gpu_pass_max_ms=unavailable') == len(stages)
        assert f'cached-redraw case={names[index]} draws=10 video_passes=0 passes=10' in lines
        assert lines[-1] == f'cached-source case={names[index]} deband_toggles=2 unpack_passes={int(not deband)}'
    adaptive = run('--case', 'pq-4k', '--hdr-adaptive', '--frames', '2', '--warmup', '1', '--profile')
    records = [fields(line) for line in adaptive.splitlines() if line.startswith('gpu-pass ')]
    assert [p['stage'] for p in records] == ['unpack-cb','unpack-cr','color',
        'hdr-measure',*(['hdr-reduce']*5),'hdr-adapt','tone-gamut','output-ordered']
    assert [(p['slot'],p['output']) for p in records if p['stage'].startswith('hdr-')] == [
        ('49','960x540'),('50','240x135'),('51','60x34'),('52','15x9'),('54','4x3'),('55','1x1'),('53','1x1')]
    assert all(p['invocations'] == '2' for p in records)
    assert 'cached-redraw case=pq-4k draws=10 video_passes=0 passes=10' in adaptive
    with tempfile.TemporaryDirectory(prefix='bulga-bench-lut-') as directory:
        path=Path(directory)/'identity.cube'; path.write_text(cube())
        output=run('--case',names[6],'--hdr-adaptive','--lut',str(path),'--frames','2','--warmup','1','--profile')
        records=[fields(line) for line in output.splitlines() if line.startswith('gpu-pass ')]
        assert [p['stage'] for p in records][-2:]==['lut','output-blue']
        lut=records[-2]; assert lut['slot']=='57' and lut['output']=='1920x1080' and lut['invocations']=='2'
        assert 'lut=true' in output and 'draws=10 video_passes=0 passes=10' in output
        path.write_text('broken')
        assert 'LUT error at line 1' in run('--case',names[0],'--lut',str(path),code=1)
    print('17 benchmark cases, CLI validation, identity plans, warmup exclusion and counter fallback passed')


if __name__ == '__main__':
    main()
