#!/usr/bin/env python3
"""GPU image oracles: normalized debanding, BT.2390/gamut mapping and blue noise."""
import argparse
import cmath
import math
from pathlib import Path
import re
import subprocess
import tempfile
from legacy_shader_oracle import legacy_shader_program
from test_output import half, encode


def pq(x):
    v = max(0., min(100., x)) ** (2610/16384) / 100 ** (2610/16384)
    return ((3424/4096 + 2413/128*v)/(1+2392/128*v)) ** (2523/32)


def unpq(x):
    v = max(0., min(1., x)) ** (32/2523)
    return 100 * (max(0., v-3424/4096)/(2413/128-2392/128*v)) ** (16384/2610)


def luminance(y, peak):
    if peak <= 100:
        return max(0., min(1., y))
    black, white = pq(0), pq(peak/100)
    scale = white-black
    target = (pq(1)-black)/scale
    knee = 1.5*target-.5
    x = max(0., min(1., (pq(y)-black)/scale))
    if x > knee:
        t = (x-knee)/(1-knee)
        x = (1+2*t)*(1-t)**2*knee + t*(1-t)**2*(1-knee) + t*t*(3-2*t)*target
    return min(1., unpq(black+x*scale))


def tone(rgb, peak, hdr, compress, mode):
    rgb = rgb[:3]
    y = sum(c*w for c, w in zip(rgb, (.2126,.7152,.0722)))
    if hdr:
        if y <= 0:
            return [0.,0.,0.,1.]
        white = peak/100
        mapped = (luminance(y, peak), min(1., y*(1+y/white**2)/(1+y)),
                  min(1., y/white), min(1., y))[mode]
        rgb = [c*mapped/y for c in rgb]; y = mapped
    if compress:
        y = min(1., max(0., y))
        limits = [1.]
        for c in rgb:
            if c > y: limits.append((1-y)/(c-y))
            if c < y: limits.append(y/(y-c))
        rgb = [y+min(limits)*(c-y) for c in rgb]
    return [half(v) for v in rgb] + [1.]


def hash32(z):
    z ^= 0x9e3779b9
    z ^= (z << 13) & 0xffffffff
    z ^= z >> 17
    return z ^ ((z << 5) & 0xffffffff)


def deband(samples, w, h, maximum, seed, radius=16, strength=3., grain=0., one_round=False):
    values = [v/maximum for v in samples]
    result = []
    def at(x,y): return values[min(h-1,max(0,y))*w+min(w-1,max(0,x))]
    for y in range(h):
        for x in range(w):
            v = at(x,y)
            for i in (1,) if one_round else (1,2):
                z = hash32(x ^ (y << 16) ^ seed ^ (i << 24))
                reach = radius*(2 if one_round else i)
                dx, dy = (z & 65535) % (reach+1), (z >> 16) % (reach+1)
                while dx*dx + dy*dy > reach**2: dy -= 1
                neighbors = [at(x+dx,y+dy),at(x-dx,y-dy),at(x-dy,y+dx),at(x+dy,y-dx)]
                mean = math.fsum(neighbors)/4
                threshold = strength/1000/i
                if abs(mean-v) < threshold and all(abs(n-v) < 4*threshold for n in neighbors):
                    v = mean
            if grain:
                noise = hash32(hash32(x ^ (y << 16) ^ seed ^ 0xa17c3721)) & 65535
                v = min(1., max(0., v + (noise/32767.5 - 1)*grain/1000))
            result.append(v)
    return result


def check_spectrum(ranks):
    assert sorted(ranks) == list(range(4096))
    low = []
    for ky in range(-3,4):
        for kx in range(-3,4):
            if kx == ky == 0: continue
            z = sum((int(r < 2048)-.5)*cmath.exp(-2j*math.pi*(kx*(i%64)+ky*(i//64))/64) for i,r in enumerate(ranks))
            low.append(abs(z)**2)
    assert sum(low)/len(low) < 50, sum(low)/len(low)
    print(f'Blue-noise low-frequency power: {sum(low)/len(low):.3f} (white-noise expectation 1024)')


def generate(root):
    code = legacy_shader_program(root, 'source_plane_gpu', 'quality_gpu')
    for case, (depth, endian, w, h, pattern, *one_round) in enumerate([
            (8,0,19,9,'flat'), (8,0,48,8,'steps'), (8,0,13,9,'grain'), (8,0,21,9,'custom'), (10,0,31,17,'ramp'), (12,1,17,31,'edge'),
            (16,0,1,9,'ramp'), (14,1,9,1,'edge'), (16,1,23,11,'ramp'),
            (9,1,7,13,'wide'), (16,0,1,1,'wide'),
            (8,0,48,8,'steps',True), (10,0,31,17,'ramp',True), (8,0,21,9,'custom',True), (12,1,17,31,'edge',True), (9,1,7,13,'wide',True)]):
        maximum = (1<<depth)-1
        samples = [round(maximum*(.5 + (0 if pattern=='flat' else .2*(x>=w//2) if pattern=='edge' else (x//3+y//5)*.0008))) for y in range(h) for x in range(w)]
        if pattern == 'steps': samples = [96 + x//12 for y in range(h) for x in range(w)]
        radius,strength,grain = {'grain':(1,0.,2.), 'custom':(5,7.,0.), 'wide':(64,9.,1.5)}.get(pattern,(16,3.,0.))
        expected = deband(samples,w,h,maximum,2,radius,strength,grain,bool(one_round))
        if pattern in ('flat','edge'): assert all(abs(v-a/maximum)<1e-12 for v,a in zip(expected,samples))
        if pattern in ('ramp', 'steps', 'grain', 'custom') and w > 1: assert any(abs(v-a/maximum)>1e-6 for v,a in zip(expected,samples))
        source = samples if depth==8 else list(b''.join(v.to_bytes(2,'big' if endian else 'little') for v in samples))
        code += f'''\n@test func deband_case_{case}() {{
        let p = ColorParameters(width: {w}, height: {h}, chroma_width: {w}, chroma_height: {h}, subsample_x: 1.0, subsample_y: 1.0,
            chroma_origin_x: 0.0, chroma_origin_y: 0.0, luma_offset: 0.0, luma_scale: 1.0, chroma_scale: 1.0,
            kr: 0.2126, kb: 0.0722, transfer: 1, primaries: 1, sample_bytes: {1 if depth==8 else 2}, sample_mask: {maximum}, big_endian: {endian}, chroma_center: 0.0, gbr: 0)
        let source: [u8; {len(source)}] = {source!r}
        let expected: [f32; {len(expected)}] = {expected!r}
        switch deband_probe(p, DebandParameters(width: {w}, height: {h}, seed: 2, radius: {radius}, strength: {strength}, grain: {grain}, one_round: {len(one_round)}, levels: 1.0, bias: 0.5), core.read_span(source), core.read_span(expected)) {{
        case .ok(let ok): assert(ok); case .err(_): assert(false) }} }}\n'''
    source = [[half(x)]*3+[1.] for x in (0.,.0001,.01,.1,.5,1.,2.,5.,10.,20.,40.,100.)]
    source += [[half(v) for v in rgb]+[1.] for rgb in ((-1.,2.,.5),(10.,.1,.2),(.1,10.,.1),(.2,.1,10.),(-.1,-.2,-.3),(1.2,.3,-.1))]
    cases = [(100,True,False,0),(1000,True,False,0),(4000,True,True,0),(10000,True,True,0),(1000,False,True,0)]
    cases += [(1000,True,False,mode) for mode in (1,2,3)]
    for index,(peak,hdr,compress,mode) in enumerate(cases):
        expected = [tone(v,peak,hdr,compress,mode) for v in source]
        curve = [luminance(i*peak/100/1000,peak) for i in range(1001)]
        assert all(a <= b+1e-10 for a,b in zip(curve,curve[1:]))
        assert abs(curve[-1]-1) < 1e-9
        code += f'''\n@test func tone_case_{index}() {{
        let source: [simd.Vector<f32,4>; {len(source)}] = {source!r}
        let expected: [simd.Vector<f32,4>; {len(expected)}] = {expected!r}
        switch tone_probe(core.read_span(source),core.read_span(expected),ToneParameters(peak: {float(peak)}, hdr: {int(hdr)}, compress: {int(compress)}, curve: {mode})) {{
        case .ok(let ok): assert(ok); case .err(_): assert(false) }} }}\n'''
    tile = (root/'native/blue_noise.h').read_text().split('{',1)[1]
    ranks = list(map(int,re.findall(r'\d+',tile)))
    check_spectrum(ranks)
    expected = [math.floor(encode(.25)*255+(r+.5)/4096) for r in ranks]
    for chunk in range(16):
        start = chunk*256
        code += f'''\nfunc blue_chunk_{chunk}(_ r: inout core.Buffer<u16>, _ e: inout core.Buffer<u8>) {{
            let ranks: [u16; 256] = {ranks[start:start+256]!r}
            let expected: [u8; 256] = {expected[start:start+256]!r}
            for v in ranks {{ r.append(v) }}
            for v in expected {{ e.append(v) }} }}\n'''
    code += '\n@test func blue_tile() { var ranks = core.buffer<u16>(capacity: 4096); var expected = core.buffer<u8>(capacity: 4096)\n'
    code += '\n'.join(f'blue_chunk_{i}(&ranks, &expected)' for i in range(16))
    code += '\nswitch blue_probe(ranks.span(), expected.span()) { case .ok(let ok): assert(ok); case .err(_): assert(false) } }\n'
    return code


def main():
    ap = argparse.ArgumentParser(description=__doc__); ap.add_argument('--compiler', required=True); ap.add_argument('--native',action='store_true')
    args = ap.parse_args(); root = Path(__file__).resolve().parent.parent
    code = generate(root)
    with tempfile.TemporaryDirectory(prefix='bulga-quality-') as d:
        path = Path(d)/'quality.yugo'; path.write_text(code)
        mode = ['--gpu-library=source'] if args.native else ['--interpret','--test-steps=300000000']
        subprocess.run([str(Path(args.compiler).resolve()),'--validation-cache=off','--test',*mode,str(path)],check=True,timeout=240)
    print('PASS deband, tone/gamut and blue-noise GPU oracles')
if __name__ == '__main__': main()
