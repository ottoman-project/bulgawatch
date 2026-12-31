#!/usr/bin/env python3
"""Exercise quality options, paused deband toggles and HDR gating through real decoding."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from probe_status import UNSUPPORTED


def run(command, status=0, **kw):
    r = subprocess.run(list(map(str,command)),capture_output=True,text=True,timeout=20,**kw)
    assert r.returncode == status, (command,r.returncode,r.stdout,r.stderr)
    return r


def main():
    ap=argparse.ArgumentParser(description=__doc__); ap.add_argument('--ffmpeg',required=True); ap.add_argument('--player',required=True)
    args=ap.parse_args(); env={k:v for k,v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    env['BULGAWATCH_TEST_RENDER']='1'
    linux = sys.platform == 'linux'; alone = [] if linux else [['--hdr-adaptive','yes'], ['--tone-map','clip']]
    for options in (*alone, ['--hdr-adaptive','maybe'],
                    ['--hdr','tone-map','--hdr-adaptive','yes','--hdr-peak','2000'],
                    ['--hdr','tone-map','--hdr-adaptive','yes','--hdr-adaptive','no'],
                    ['--probe','--hdr-adaptive','no'], ['--probe','--output-depth','16'],
                    ['--hdr','native','--output-depth','8'], ['--hdr','native','--lut','bad.cube'],
                    ['--hdr','native','--hdr-percentile','99'], ['--hdr','tone-map','--hdr-percentile','101'],
                    ['--hdr','tone-map','--hdr-adaptive','no','--hdr-percentile','99'],
                    ['--hdr','tone-map','--hdr-percentile','97','--hdr-peak','500'],
                    ['--deband-strength','nan'], ['--deband-radius','65'],
                    ['--deband-radius','1.5'], ['--deband-grain','-1'], ['--output-depth','16','--dither','ordered'],
                    ['--chroma','bad'], ['--sigmoid','bad'], ['--sigmoid','yes','--sigmoid','no']):
        run([args.player,*options,'unused'],status=2,env=env)
    with tempfile.TemporaryDirectory(prefix='bulga-render-') as d:
        for transfer in ('bt709','smpte2084','arib-std-b67'):
            clip=Path(d)/(transfer+'.mkv')
            run([args.ffmpeg,'-v','error','-f','lavfi','-i','testsrc2=size=320x180:rate=24:duration=3',
                 '-vf',f'format=yuv420p10le,setparams=color_primaries=bt2020:color_trc={transfer}:colorspace=bt2020nc','-c:v','ffv1','-color_trc',transfer,'-color_primaries','bt2020',
                 '-colorspace','bt2020nc',clip])
            hdr=transfer!='bt709'
            if hdr:
                rejected=run([args.player,'--video-only',*(['--hdr','reject'] if linux else []),clip],status=1,
                    env={**env, 'BULGAWATCH_TEST_RENDER':'reject'})
                assert str(-UNSUPPORTED) in rejected.stdout.splitlines(), rejected.stdout
            for quality in (False,True):
                options=['--render-quality','quality'] if quality else []
                if hdr: options+=['--hdr','tone-map']
                r=run([args.player,'--video-only','--stats',*options,clip],env=env)
                line=next(line for line in r.stdout.splitlines() if line.startswith('render-toggle '))
                assert f'hdr={int(hdr)}' in line and f'source={4 if hdr else 0}' in line, line
                assert 'seeks=0' in r.stderr and 'rate_changes=0' in r.stderr, r.stderr
                assert ('dither blue-noise' if quality else 'dither ordered') in r.stdout
                print('PASS',transfer,'quality' if quality else 'compatibility',line)
            adaptive=run([args.player,'--video-only','--hdr','tone-map','--hdr-adaptive','yes',clip],env=env)
            assert f'adaptive={int(hdr)}' in adaptive.stdout, adaptive.stdout
            extended=run([args.player,'--video-only','--hdr','tone-map','--tone-map','reinhard',
                '--hdr-percentile','99.8','--scale','ewa-lanczossharp','--sigmoid','yes',
                '--chroma','bicubic','--deband-strength','5','--deband-radius','12','--deband-grain','1',
                '--output-depth','16',clip],env=env)
            assert 'strength=5.000 radius=12 grain=1.000 cubic=1 output=1 percentile=99.8000' in extended.stdout
            assert 'scaler ewa-lanczossharp' in extended.stdout and f'adaptive={int(hdr)}' in extended.stdout
            if hdr:
                native=run([args.player,'--video-only','--render-quality','quality','--hdr','native',clip],env=env)
                assert 'output=2' in native.stdout and 'dither none' in native.stdout
                r=run([args.player,'--video-only','--hdr','tone-map','--hdr-peak','2000',clip],env=env)
                assert 'peak=2000 source=1 hdr=1' in r.stdout
if __name__=='__main__': main()
