#!/usr/bin/env python3
"""Compile a Yugo hook into a loadable BulgaWatch shader package (no player rebuild)."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent.parent
ABI = 'bulga-linear-rgba16f-v1'
STAGES = ('pre-scale', 'post-scale', 'display')
AUXILIARY = ('source', 'stage')
TARGETS = {'metal': 'metal3.1', 'vulkan': 'vulkan1.3'}
HOST = 'metal' if sys.platform == 'darwin' else 'vulkan'


def compile_shader(compiler, source, output, header=None, *, stage='display', aux=None, compute=False, target=HOST):
    source, output = Path(source).resolve(), Path(output).resolve()
    compiler = Path(compiler).resolve()
    if source == output:
        raise ValueError('output must differ from the Yugo source')
    body = source.read_text()
    if len(body.encode()) > 1024 * 1024:
        raise ValueError('shader source exceeds 1 MiB')
    if stage not in STAGES or (aux and aux not in AUXILIARY) or (aux and compute) or target not in TARGETS:
        raise ValueError('choose a valid stage and use auxiliary textures only with fragment hooks')
    shaders = ROOT / 'src/shaders'
    wrappers = ['hook_compute'] if compute else ['hook_vertex', 'hook_aux' if aux else 'hook_fragment']
    api = ''.join((shaders / (name + '.yugo')).read_text() for name in ['hook_api', *wrappers])
    with tempfile.TemporaryDirectory(prefix='bulga-hook-') as directory:
        root = Path(directory)
        program = root / 'hook.yugo'
        program.write_text(api + '\n' + body)
        vulkan = target == 'vulkan'
        code = ('spirv', 'spv') if vulkan else ('msl', 'metal')
        for mode, suffix in (code, ('gpu-reflection', 'json'), ('gpu-header', 'h')):
            subprocess.run([str(compiler), '--validation-cache=off', '--gpu-target=' + TARGETS[target], '--emit-' + mode,
                            '-I', str(source.parent), '-o', str(root / ('hook.' + suffix)), str(program)],
                           check=True, timeout=120)
        reflection = json.loads((root / 'hook.json').read_text())
        entries = {e['name']: e for e in reflection['entries']}
        if (reflection.get('version') != 1 or reflection.get('language') != TARGETS[target] or
                len(entries) != (1 if compute else 2)):
            raise ValueError('expected only the Bulga hook entry points with reflection v1 / ' + TARGETS[target])
        if compute:
            entry = entries['Main.hook_kernel']
            expected = [('image', 0, 16, 'view', 'ReadSpan<simd.Vector<f16, 4>>'),
                        ('output', 16, 16, 'view', 'WriteSpan<simd.Vector<f16, 4>>')]
            if entry['stage'] != 'kernel' or entry.get('groupCapacity') or entry.get('fullSubgroups'):
                raise ValueError('unexpected hook kernel requirements')
        else:
            vertex = entries['Main.hook_corner']
            entry = entries['Main.hook_aux_fragment' if aux else 'Main.hook_fragment']
            if vertex['stage'] != 'vertex' or vertex['arguments']['size'] or entry['stage'] != 'fragment':
                raise ValueError('unexpected hook vertex or fragment signature')
            expected = [('image', 0, 16, 'texture', 'gpu.TextureRead<gpu.Rgba16Float>')]
            if aux:
                expected.append(('aux', 16, 16, 'texture', 'gpu.TextureRead<gpu.Rgba16Float>'))
        offset = 16 * len(expected)
        expected.append(('p', offset, 32, 'value', 'Main.HookParameters'))
        fields = entry['arguments']['fields']
        if (entry['arguments']['size'] != offset + 32 or entry['arguments']['alignment'] != 8 or
            [(f['name'], f['offset'], f['size'], f['kind'], f['type']) for f in fields] != expected or
            any(f.get('access') != ('write' if f['name'] == 'output' else 'read') for f in fields[:-1]) or
            any(f.get('format') != 'gpu.Rgba16Float' for f in fields if f['kind'] == 'texture')):
            raise ValueError('compiler exported an incompatible hook argument ABI')
        declarations = (root / 'hook.h').read_text()
        for index, name in enumerate(('p0', 'p1', 'p2', 'p3', 'time', 'frame', 'reserved0', 'reserved1')):
            if not re.search(r'offsetof\(hook_Main_HookParameters, ' + name + r'\) == ' + str(index * 4) + r'\b', declarations):
                raise ValueError('compiler exported an incompatible hook parameter layout')
        sites = reflection.get('traps', [])
        prefix_lines = api.count('\n') + 1
        for site in sites:
            if Path(site.get('file', '')).resolve() == program.resolve() and site.get('line', 0) > prefix_lines:
                site['file'], site['line'] = str(source), site['line'] - prefix_lines
        package = dict(format='bulgawatch-yugo-shader', version=1, abi=ABI, name=source.stem,
                       traps=sites,
                       compiler_sha256=hashlib.sha256(compiler.read_bytes()).hexdigest(),
                       input_sha256=hashlib.sha256((api + '\n' + body).encode()).hexdigest())
        if vulkan:
            package.update(spirv=base64.b64encode((root / 'hook.spv').read_bytes()).decode())
        else:
            package.update(source=(root / 'hook.metal').read_text())
        if stage != 'display' or compute or aux:
            package.update(version=2, abi='bulga-linear-rgba16f-v2', stage=stage, aux=aux or 'none')
        if compute:
            package.update(kernel=entry['symbols'][target])
        else:
            package.update(vertex=vertex['symbols'][target], fragment=entry['symbols'][target])
        encoded = json.dumps(package, ensure_ascii=True, indent=2) + '\n'
        if len(encoded.encode()) > 16 * 1024 * 1024:
            raise ValueError('compiled shader package exceeds 16 MiB')
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=output.parent, delete=False) as staged:
            staged.write(encoded)
        Path(staged.name).replace(output)
        if header:
            Path(header).parent.mkdir(parents=True, exist_ok=True)
            Path(header).write_text(declarations)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler', type=Path, default=ROOT / 'build/toolchain/bin/yugoc')
    parser.add_argument('--input', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--header', type=Path, help='also export the canonical native binding header')
    parser.add_argument('--stage', choices=STAGES, default='display')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--aux', choices=AUXILIARY, help='bind a second read-only texture')
    mode.add_argument('--compute', action='store_true', help='compile a per-pixel Yugo kernel')
    parser.add_argument('--target', choices=TARGETS, default=HOST, help='where the package will be used (default: this system)')
    args = parser.parse_args()
    try:
        compile_shader(args.compiler, args.input, args.output, args.header,
                       stage=args.stage, aux=args.aux, compute=args.compute, target=args.target)
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as error:
        parser.exit(1, f'Could not compile shader: {error}\n')
    print(args.output)


if __name__ == '__main__':
    main()
