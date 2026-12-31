#!/usr/bin/env python3
"""Compile user Yugo effects, check CLI wiring and validate the renderer's output."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from compile_shader import compile_shader, HOST, ROOT


def run(args, expected=0):
    result = subprocess.run(list(map(str,args)),capture_output=True,text=True,timeout=60)
    assert result.returncode == expected, (args,result.returncode,result.stdout,result.stderr)
    return result


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--compiler',required=True)
    parser.add_argument('--native',required=True)
    parser.add_argument('--player',required=True)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bulga-hooks-') as directory:
        root=Path(directory)
        paths=[]
        bodies={
            'invert': 'let v=image.sample(gpu.LinearClampToEdge(), at: uv); return [1.0-v[0],1.0-v[1],1.0-v[2],1.0]',
            'state': 'return [p.time / 10.0, f32(p.frame) / 10.0, p.p1, 1.0]',
            'trap': 'assert(p.p0 >= 0.0); return image.sample(gpu.LinearClampToEdge(), at: uv)',
        }
        for name in ('identity','exposure','invert','state','trap','sharpen'):
            source=ROOT/'examples/shaders'/f'{name}.yugo'
            if name in bodies:
                source=root/f'{name}.yugo'
                source.write_text('func hook(_ image: gpu.TextureRead<gpu.Rgba16Float>, _ uv: simd.Vector<f32, 2>, _ p: HookParameters) -> simd.Vector<f32, 4> { '+bodies[name]+' }\n')
            output=root/f'{name}.bulgashader'
            compile_shader(args.compiler,source,output); paths.append(output)
        for name, stage, aux, compute in [('compute_exposure','pre-scale',None,True),
                                         ('source_mix','post-scale','source',False),
                                         ('source_mix','display','stage',False)]:
            output=root/f'{name}-{stage}.bulgashader'
            compile_shader(args.compiler,ROOT/'examples/shaders'/f'{name}.yugo',output,
                           stage=stage,aux=aux,compute=compute)
            paths.append(output)
        valid=json.loads(paths[0].read_text())
        kernel=json.loads(paths[6].read_text())
        aux_hook=json.loads(paths[7].read_text())
        code='source' if HOST=='metal' else 'spirv'
        invalid=[[],dict(valid,abi='future'),dict(valid,**{code:'not a shader'}),dict(valid,version=2),
                 dict(kernel,stage='unknown'),dict(kernel,aux='source'),dict(kernel,kernel='bad'),
                 dict(aux_hook,aux='none'),dict(aux_hook,stage='bad')]
        if HOST=='metal': invalid.append(dict(valid,traps=[{}]))
        else: invalid.append(dict(valid,spirv=valid['spirv'][:-4]))
        for i,data in enumerate(invalid):
            path=root/f'invalid-{i}.json'; path.write_text(json.dumps(data)); paths.append(path)
        paths.append(root/'missing.bulgashader')
        print(run([args.native,*paths]).stdout,end='')
        for options in (['--shader'],['--shader',''],['--shader-params','1,2,3,4'],
                        ['--audio-only','--shader','x'],['--probe','--shader','x'],['--list-tracks','--shader','x'],
                        ['--shader','x']*9):
            run([args.player,*options,'unused'],2)
        for value in ('1,2,3','1,2,3,4,5',',1,2,3','1,,2,3','nan,0,0,0','inf,0,0,0','1e39,0,0,0','1,2,3,'):
            run([args.player,'--shader','x','--shader-params',value,'unused'],2)
        if HOST=='metal':
            result=run([args.player,'--shader','one','--shader-params','0.5,-2,3,4',
                        '--shader','two','unused'],1)
            assert 'shader-hook path=one params=0.500000,-2.000000,3.000000,4.000000' in result.stdout
            assert 'shader-hook path=two params=1.000000,0.000000,0.000000,0.000000' in result.stdout
    print('PASS native shader packages and player CLI')


if __name__=='__main__': main()
