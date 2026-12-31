#!/usr/bin/env python3
"""Compare the native audio decoders with FFmpeg, channel by channel."""
import argparse
import array
import hashlib
import json
import math
import os
import random
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LAYOUTS = {1: 'mono', 2: 'stereo', 3: '3.0', 4: 'quad', 5: '5.0', 6: '5.1', 7: '6.1', 8: '7.1'}


def run(*cmd, code=0, env=None):
    done = subprocess.run([str(x) for x in cmd], capture_output=True, timeout=60, env=env)
    if code is not None and done.returncode != code:
        raise AssertionError(f'{cmd} exited with {done.returncode}\n{done.stdout[-300:]}\n{done.stderr[-1000:].decode(errors="replace")}')
    return done.stdout


class Bits:
    def __init__(self):
        self.value, self.count = 0, 0

    def put(self, value, width):
        assert 0 <= value < 1 << width
        self.value, self.count = self.value << width | value, self.count+width

    def bytes(self, size):
        assert self.count <= size*8, (self.count, size*8)
        return (self.value << size*8-self.count).to_bytes(size, 'big')


WIDE = [2**n-1 for n in range(2, 17)]
FULL = [(3, 4, WIDE), (8, 4, [3, 5, 7, 9, *WIDE[2:12], 65535]), (12, 3, [3, 5, 7, 9, 15, 31, 65535]), (7, 2, [3, 5, 65535])]
SMALL = [(2, 4, [3, 5, 9, *WIDE[2:14]]), (10, 3, [3, 5, 9, 15, 31, 63, 127])]
LOW = [(4, 4, [3, 5, 7, 9, *WIDE[2:13]]), (7, 3, [3, 5, 9, 15, 31, 63, 127]), (19, 2, [3, 5, 9])]
LAYER2 = {1: [32, 48, 56, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 384], 0: [8, 16, 24, 32, 40, 48, 56, 64, 80, 96, 112, 128, 144, 160]}
LAYER1 = {1: [32*n for n in range(1, 15)], 0: [32, 48, 56, 64, 80, 96, 112, 128, 144, 160, 176, 192, 224, 256]}


def mpeg_frame(rng, layer, rate, kilobits, mode, extension=0, crc=False, pad=0):
    """One MPEG audio frame of random but valid content. No encoder here writes
    Layer I, and FFmpeg's never writes joint stereo or most quantizers."""
    version = 1 if rate >= 32000 else 0
    base = rate*(1 if version else 2)
    channels = 1 if mode == 3 else 2
    bound = 4+4*extension if mode == 1 else 32
    size = (12000*kilobits//rate+pad)*4 if layer == 1 else 144000*kilobits//rate+pad
    if layer == 1:
        rows = [(4, WIDE[:14])]*32
    else:
        each = kilobits/channels
        table = LOW if not version else SMALL if each <= 48 else FULL
        count = 30 if not version else (12 if rate == 32000 else 8) if each <= 48 else 27 if rate == 48000 or each <= 80 else 30
        rows = [(width, steps) for n, width, steps in table for _ in range(n)][:count]
    head, body = Bits(), Bits()
    index = (LAYER1 if layer == 1 else LAYER2)[version].index(kilobits)+1
    for value, width in ((0xffe | 1, 12), (version, 1), (4-layer, 2), (0 if crc else 1, 1), (index, 4), ((44100, 48000, 32000).index(base), 2),
                         (pad, 1), (0, 1), (mode, 2), (extension, 2), (0, 4)):
        head.put(value, width)
    left = size*8-32-(16 if crc else 0)-sum(width*(1 if sb >= bound else channels) for sb, (width, _) in enumerate(rows))
    slots = 12 if layer == 1 else 36
    chosen = {}
    order = [(sb, ch) for sb in range(len(rows)) for ch in range(1 if sb >= bound else channels)]
    rng.shuffle(order)
    for sb, ch in order:
        n = rng.choice([0, *rows[sb][1]])
        shared = channels if sb >= bound else 1
        three = {3: 5, 5: 7, 9: 10}.get(n) if layer == 2 else None
        cost = (three*12 if three else n.bit_length()*slots)+shared*(20 if layer == 2 else 6)
        if n and cost <= left:
            left -= cost
            chosen[sb, ch] = n
    steps = [[chosen.get((sb, 0 if sb >= bound else ch), 0) for ch in range(channels)] for sb in range(len(rows))]
    for sb, (width, names) in enumerate(rows):
        for ch in range(1 if sb >= bound else channels):
            body.put(names.index(steps[sb][ch])+1 if steps[sb][ch] else 0, width)
    share = {}
    if layer == 2:
        for sb in range(len(rows)):
            for ch in range(channels):
                if steps[sb][ch]:
                    share[sb, ch] = rng.randrange(4)
                    body.put(share[sb, ch], 2)
    covered = [head.value >> i & 1 for i in range(15, -1, -1)]+[body.value >> i & 1 for i in range(body.count-1, -1, -1)]
    for sb in range(len(rows)):
        for ch in range(channels):
            if steps[sb][ch]:
                for _ in range({0: 3, 2: 1}.get(share.get((sb, ch), 2), 2)):
                    body.put(rng.randrange(6, 63), 6)
    for _ in range(slots if layer == 1 else 12):
        for sb in range(len(rows)):
            for ch in range(1 if sb >= bound else channels):
                n = steps[sb][ch]
                three = {3: 5, 5: 7, 9: 10}.get(n) if layer == 2 else None
                if n and three:
                    body.put(rng.randrange(n**3), three)
                elif n:
                    for _ in range(1 if layer == 1 else 3):
                        body.put(rng.randrange(n), n.bit_length())
    if crc:
        value = 0xffff
        for bit in covered:
            value = (value << 1 & 0xffff) ^ (0x8005 if (value >> 15) != bit else 0)
        head.put(value, 16)
    return head.bytes(head.count//8)+body.bytes(size-head.count//8)


SAMPLES = {
    'millers_crossing_4.0.ac3': -60, 'monsters_inc_2.0_192_small.ac3': -60, 'monsters_inc_5.1_448_small.ac3': -60,
    'serenity_english_5.1_1536_small.eac3': -90, 'the_great_wall_7.1.eac3': -70, 'coupling_aht.ec3': -85,
    'csi_miami_5.1_256_spx_small.eac3': -50, 'csi_miami_stereo_128_spx.eac3': -50, 'matrix2_commentary1_stereo_192_small.eac3': -60,
    'mp3ac325-4864-small.ts': -60,
}


OTHERS = {'2.1': 3, '3.0(back)': 3, '4.0': 4, 'quad(side)': 4, '4.1': 5, '5.0(side)': 5, '5.1(side)': 6, '6.1(back)': 7, '7.1(wide)': 8}


class Suite:
    def __init__(self, args, root):
        self.args, self.root = args, root

    def signal(self, layout, seconds=1.2, rate=48000, channels=None):
        count = channels or next((n for n, name in LAYOUTS.items() if name == layout), 0) or OTHERS[layout]
        parts = [f'0.3*sin({2*math.pi*(i*210+60)}*t)+0.2*sin({2*math.pi*i*1370 % (math.pi*rate)}*t)*lt(mod(t\\,0.21)\\,0.03)'
                 f'+0.05*(random({i})-0.5)*gt(t\\,0.6)' for i in range(1, count+1)]
        return f'aevalsrc={"|".join(parts)}:s={rate}:d={seconds}:c={layout}'

    def make(self, name, source, *options):
        path = self.root/name
        run(self.args.ffmpeg, '-nostdin', '-y', '-v', 'error', '-f', 'lavfi', '-i', source, *options, path)
        return path

    def convert(self, source, name, *options):
        path = self.root/name
        run(self.args.ffmpeg, '-nostdin', '-y', '-v', 'error', '-i', source, *options, path)
        return path

    def reference(self, path, form, *options):
        return run(self.args.ffmpeg, '-nostdin', '-v', 'error', *options, '-i', path, '-map', '0:a:0', '-f', form, '-')

    def decode(self, path, mode='--audio', at=None):
        return run(self.args.reader, mode, path, *([] if at is None else [at]))

    def describe(self, path):
        out = run(self.args.ffprobe, '-v', 'error', '-select_streams', 'a:0', '-show_entries', 'stream=channels,sample_rate', '-of', 'json', path)
        s = json.loads(out)['streams'][0]
        return s['channels'], int(s['sample_rate'])

    def exact(self, path):
        ours, theirs = self.decode(path, '--exact'), self.reference(path, 's32le')
        assert ours == theirs, (path.name, len(ours), len(theirs))
        return ours

    def close(self, path, floor, *options, slack=2048, lfe=False):
        channels, rate = self.describe(path)
        ours, theirs = array.array('f', self.decode(path)), array.array('f', self.reference(path, 'f32le', *options))
        assert len(ours) % channels == 0 and abs(len(ours)-len(theirs)) <= slack*channels, (path.name, len(ours)//channels, len(theirs)//channels)
        count = min(len(ours), len(theirs))
        found = []
        for c in range(channels):
            error = power = 0.0
            for x, y in zip(ours[c:count:channels], theirs[c:count:channels]):
                error += (x-y)**2
                power += y*y
            found.append(200.0 if error == 0 else 10*math.log10(max(power, 1e-30)/error))
        assert min(found) >= floor and (not lfe or found[min(3, channels-1)] >= 75), (path.name, [round(x) for x in found])
        return min(found)

    def seeks(self, path, floor=None):
        channels, rate = self.describe(path)
        whole = array.array('f', self.decode(path))
        length = len(whole)//channels
        for ms in (0, 1, 333, 777, length*1000//rate-20):
            start = min(length, ms*rate//1000+(1 if ms*rate % 1000 >= 500 else 0))
            for mode in ('--audio', '--audio-warm'):
                part = array.array('f', self.decode(path, mode, ms))
                want = whole[start*channels:]
                assert len(part) == len(want), (path.name, mode, ms, len(part)//channels, len(want)//channels)
                if floor is None:
                    assert part == want, (path.name, mode, ms)
                else:
                    assert max(abs(a-b) for a, b in zip(part, want)) < floor, (path.name, mode, ms)

    def damage(self, path, turns=12):
        data, rng = path.read_bytes(), random.Random(path.name)
        for turn in range(turns):
            broken = bytearray(data)
            if turn % 3 == 0:
                broken = broken[:rng.randrange(len(data))]
            for _ in range((0, 1, 40)[turn % 3]):
                broken[rng.randrange(len(broken))] ^= 1 << rng.randrange(8)
            target = self.root/f'damaged-{turn}-{path.name}'
            target.write_bytes(broken)
            done = subprocess.run([str(self.args.reader), '--audio', str(target)], capture_output=True, timeout=60)
            assert 0 <= done.returncode < 210 and b'panic' not in done.stderr, (path.name, turn, done.returncode, done.stderr[-300:])
            target.unlink()

    def copies(self, path, formats, codec, *options):
        channels, rate = self.describe(path)
        ours, theirs = self.decode(path), self.reference(path, 'f32le', *options)
        for form in formats:
            suffix = {'matroska': 'mkv', 'fragmented': 'frag.mp4', 'mpegts': 'ts'}.get(form, form)
            target = self.root/f'{path.name}.{suffix}'
            run(self.args.remux, form, path, target)
            name = run(self.args.ffprobe, '-v', 'error', '-show_entries', 'stream=codec_name', '-of', 'csv=p=0', target).decode().split()[0].strip(',')
            # Every MPEG layer has the same type in MP4, which FFmpeg calls MP3.
            assert name == codec or (codec == 'mp2' and suffix.endswith('mp4') and name == 'mp3'), (target.name, name)
            for what, a, b in (('native', self.decode(target), ours), ('FFmpeg', self.reference(target, 'f32le', *options), theirs)):
                if what == 'FFmpeg' and codec == 'opus':
                    # FFmpeg does not trim the end of Opus in MP4.
                    assert abs(len(a)-len(b)) < 4*channels*960
                    a, b = a[:len(b)], b[:len(a)]
                if (form == 'mpegts' or what == 'FFmpeg' and form == 'fragmented') and b in a and len(a)-len(b) < 4*channels*2048:
                    # Transport streams cannot trim sound, and FFmpeg ignores the
                    # edit list of fragmented files.
                    continue
                if what == 'FFmpeg' and path.suffix == '.mp4' and b.startswith(a) and len(b)-len(a) < 4*channels*2048:
                    # A short last frame in MP4 becomes padding, which FFmpeg
                    # only cuts in the copy.
                    continue
                assert a == b, (target.name, what, len(a)//4//channels, len(b)//4//channels)

    def lossless(self):
        def flac(name, source, *options):
            path = self.make(name, source, '-c:a', 'flac', *options)
            pcm = self.exact(path)
            if path.suffix == '.flac':
                head = path.read_bytes()[8:42]
                depth = ((head[12] & 1) << 4 | head[13] >> 4)+1
                width = (depth+7)//8
                samples = b''.join(pcm[i+4-width:i+4] for i in range(0, len(pcm), 4))
                assert hashlib.md5(samples).digest() == head[18:], (name, depth, 'checksum')
        for n, layout in LAYOUTS.items():
            for form in ('s16', 's32'):
                yield lambda n=n, layout=layout, form=form: flac(f'flac-{n}-{form}.flac', self.signal(layout), '-sample_fmt', form)
        stereo = self.signal('stereo')
        experimental = ('-strict', '-2')
        for name, source, *options in (
                ('stereo-32', stereo, '-sample_fmt', 's32', '-bits_per_raw_sample', 32, *experimental),
                ('mono-32', self.signal('mono'), '-sample_fmt', 's32', '-bits_per_raw_sample', 32, *experimental),
                ('small', stereo, '-frame_size', 192), ('odd-size', stereo, '-frame_size', 4001),
                ('verbatim', 'anoisesrc=d=1:a=1:r=48000'), ('silence', 'anullsrc=r=44100:cl=stereo:d=1'),
                ('fixed', stereo, '-lpc_type', 'fixed'), ('none', stereo, '-compression_level', 0),
                ('long', stereo, '-lpc_type', 'cholesky', '-min_prediction_order', 20, '-max_prediction_order', 32, *experimental),
                ('192k', self.signal('stereo', rate=192000, seconds=.5), '-sample_fmt', 's32'), ('odd-rate', self.signal('stereo', rate=12345)),
                ('side', self.signal('5.1(side)'))):
            yield lambda name=name, source=source, options=options: flac(f'flac-{name}.flac', source, *options)

        def alac(name, encoder, source, *options):
            self.exact(self.make(name, source, '-c:a', encoder, *options))
        for n, layout in {**LAYOUTS, 4: '4.0', 7: '6.1(back)', 8: '7.1(wide)'}.items():
            for form in ('s16p', 's32p'):
                yield lambda n=n, layout=layout, form=form: alac(f'alac-{n}-{form}.m4a', 'alac', self.signal(layout), '-sample_fmt', form)
        for name, source, *options in (('verbatim', stereo, '-compression_level', 0), ('fixed', stereo, '-compression_level', 1),
                                       ('orders', stereo, '-min_prediction_order', 1, '-max_prediction_order', 30),
                                       ('noise', 'anoisesrc=d=1:a=1:r=48000'), ('silence', 'anullsrc=r=44100:cl=stereo:d=1')):
            yield lambda name=name, source=source, options=options: alac(f'alac-{name}.m4a', 'alac', source, *options)
        if self.has('alac_at'):
            for n in (1, 2, 6):
                yield lambda n=n: alac(f'alac-apple-{n}.m4a', 'alac_at', self.signal(LAYOUTS[n]))

        def files(name, codec, formats, *options):
            path = self.make(name, self.signal('5.1(side)' if codec == 'flac' else '5.1'), '-c:a', codec, *options)
            self.seeks(path)
            self.copies(path, formats, codec)
            self.damage(path)
        every = ('matroska', 'mp4', 'fragmented', 'ogg')
        yield lambda: files('files.flac', 'flac', every)
        yield lambda: files('files.oga', 'flac', every)
        yield lambda: files('files.mkv', 'flac', every)
        yield lambda: files('files.mp4', 'flac', every)
        yield lambda: files('files.m4a', 'alac', every[:3])
        yield lambda: files('alac.mkv', 'alac', every[:3])

        def tagged():
            path = self.make('plain.flac', self.signal('stereo', 3), '-c:a', 'flac', '-metadata', 'title=A title')
            whole, data = self.decode(path, '--exact'), path.read_bytes()
            other = self.root/'tagged.flac'
            other.write_bytes(b'ID3\3\0\0\0\0\0\x0a'+bytes(10)+data+b'TAG'+bytes(125))
            assert self.decode(other, '--exact') == whole
            unknown = bytearray(data)
            unknown[21] &= 0xf0
            unknown[22:26] = bytes(4)
            other.write_bytes(unknown)
            assert self.decode(other, '--exact') == whole
            self.seeks(other)
        yield tagged

    def layers(self):
        def random_stream(layer, rate, mode, crc):
            version = 1 if rate >= 32000 else 0
            rng = random.Random(f'{layer} {rate} {mode} {crc}')
            choices = (LAYER1 if layer == 1 else LAYER2)[version]
            if layer == 1:
                choices = [n for n in choices if n >= 64]
            if layer == 2 and version:
                choices = [n for n in choices if (n <= 192 if mode == 3 else n >= 64 and n != 80)]
            path = self.root/f'random-{rate}-{mode}-{int(crc)}.mp{layer}'
            path.write_bytes(b''.join(mpeg_frame(rng, layer, rate, choices[i % len(choices)], mode, i % 4 if mode == 1 else 0, crc, i % 2 if rate % 11025 == 0 else 0)
                                      for i in range(3*len(choices))))
            self.close(path, 100, '-c:a', f'mp{layer}float')
        for layer in (1, 2):
            for rate in (48000, 44100, 32000, 24000, 22050, 16000):
                for mode in (0, 1, 3):
                    yield lambda layer=layer, rate=rate, mode=mode: random_stream(layer, rate, mode, rate % 2 == 0 and mode != 0)

        def file(suffix, layout, *options):
            path = self.make(f'tones-{layout}.{suffix}', self.signal(layout, 2), '-c:a', 'mp2', *options)
            self.close(path, 100, '-c:a', 'mp2float')
            self.seeks(path, 1e-5)
            self.copies(path, ('matroska', 'mp4', 'fragmented', 'mpegts'), 'mp2', '-c:a', 'mp2float')
            self.damage(path)
        yield lambda: file('mp2', 'stereo')
        yield lambda: file('mp2', 'mono', '-b:a', '64k')
        yield lambda: file('mkv', 'stereo', '-b:a', '256k')
        yield lambda: file('mp4', 'stereo')
        yield lambda: file('ts', 'stereo')

    def surround(self):
        def aac(name, source, *options):
            self.close(self.make(name, source, *options), 100)
        for layout in ('3.0', '4.0', '5.0', '5.1', '7.1', '5.1(side)'):
            tag = layout.replace('(', '-').strip(')')
            yield lambda layout=layout, tag=tag: aac(f'aac-{tag}.m4a', self.signal(layout), '-c:a', 'aac', '-b:a', '400k')
        def numbered(layout, number):
            """FFmpeg 9 uses these numbers. Version 8 stores 7.1 with the same elements under number 7."""
            path = self.make(f'aac-number-{number}.m4a', self.signal(layout), '-c:a', 'aac', '-b:a', '400k')
            data = path.read_bytes()
            wanted, older = (bytes([0x11, 0x80 | n << 3, 0x56, 0xe5]) for n in (number, 7))
            if wanted not in data:
                if number != 12:
                    print('FFmpeg does not number', layout+': skipped')
                    return
                assert data.count(older) == 1, layout
                path.write_bytes(data.replace(older, wanted))
            self.close(path, 100)
            # The headers of a transport stream have no room for these numbers.
            for form, status in (('mp4', 0), ('matroska', 0), ('mpegts', None)):
                target = self.root/f'{path.name}.{form}'
                done = subprocess.run([str(self.args.remux), form, str(path), str(target)], capture_output=True, timeout=60)
                assert (done.returncode == 0) == (status == 0), (path.name, form, done.returncode)
                if status == 0:
                    assert self.decode(target) == self.decode(path), target.name
        yield lambda: numbered('6.1(back)', 11)
        yield lambda: numbered('7.1', 12)
        yield lambda: aac('aac-side.aac', self.signal('5.1(side)'), '-c:a', 'aac', '-b:a', '400k')
        if self.has('aac_at'):
            yield lambda: aac('aac-apple-5.1.m4a', self.signal('5.1'), '-c:a', 'aac_at', '-b:a', '384k')
            yield lambda: aac('aac-apple-7.1.m4a', self.signal('7.1(wide)'), '-c:a', 'aac_at', '-b:a', '448k')

        def opus(n, suffix):
            path = self.make(f'opus-{n}.{suffix}', self.signal(LAYOUTS[n]), '-c:a', 'libopus', '-mapping_family', 1, '-b:a', f'{70*n}k')
            self.close(path, 70)
            self.copies(path, ('matroska', 'mp4', 'ogg'), 'opus')
        for n in range(3, 9):
            yield lambda n=n: opus(n, ('ogg', 'mkv', 'mp4')[n % 3])

        def pcm(layout, form):
            path = self.make(f'pcm-{layout.strip(")").replace("(", "-")}-{form}.wav', self.signal(layout), '-c:a', form)
            assert self.decode(path) == self.reference(path, 'f32le'), path.name
        for layout in ('3.0', '5.1', '5.1(side)', '7.1'):
            for form in ('pcm_s16le', 'pcm_s24le', 'pcm_f32le'):
                yield lambda layout=layout, form=form: pcm(layout, form)

        def vorbis(n):
            """Ogg keeps no layout, so the order of the coded channels matters."""
            path = self.root/f'vorbis-{n}.ogg'
            path.write_bytes(run(self.args.vorbis, '--fixture', n, 48000, 'transitions'))
            self.close(path, 100)
            self.copies(path, ('matroska', 'ogg'), 'vorbis')
        if self.args.vorbis:
            for n in range(3, 9):
                yield lambda n=n: vorbis(n)

    def dolby(self):
        """AC-3 and E-AC-3. Bins without bits get noise, which differs between decoders."""
        def name(layout):
            return layout.replace('(', '-').strip(')')

        def file(codec, layout, suffix, *options, floor=45, rate=48000, whole=False):
            tag = '-'.join(str(o).strip('-') for o in options)
            path = self.make(f'{codec}-{name(layout)}-{rate}{tag}.{suffix}', self.signal(layout, 1.6, rate), '-c:a', codec, *options)
            self.close(path, floor, lfe=layout.endswith(('.1', '.1(side)')))
            if whole:
                self.seeks(path)
                self.copies(path, ('matroska', 'mp4', 'fragmented', 'mpegts'), codec)
                self.damage(path)
        for codec in ('ac3', 'eac3'):
            for layout, rate in (('mono', 96), ('stereo', 192), ('3.0', 256), ('3.0(back)', 256), ('4.0', 320), ('quad(side)', 320),
                                 ('5.0(side)', 384), ('5.1(side)', 448), ('2.1', 256), ('4.1', 384)):
                yield lambda codec=codec, layout=layout, rate=rate: file(codec, layout, codec, '-b:a', f'{rate}k', floor=24)
            for rate in (44100, 32000):
                yield lambda codec=codec, rate=rate: file(codec, '5.1(side)', codec, '-b:a', '448k', rate=rate, floor=24)
            yield lambda codec=codec: file(codec, 'stereo', codec, '-b:a', '96k', floor=8)
            yield lambda codec=codec: file(codec, '5.1(side)', codec, '-b:a', '192k', floor=8)
            for suffix in (codec, 'mkv', 'mp4', 'ts'):
                yield lambda codec=codec, suffix=suffix: file(codec, '5.1(side)', suffix, floor=24, whole=True)
        for rate in (2048, 4096, 6144):
            yield lambda rate=rate: file('eac3', '5.1(side)', 'eac3', '-b:a', f'{rate}k', whole=True)

        def sample(path, limits):
            channels, rate = self.describe(path)
            ours, theirs = (array.array('f', data[:4*channels*rate*8]) for data in (self.decode(path), self.reference(path, 'f32le')))
            count = min(len(ours), len(theirs))
            assert count > 0 and len(theirs)-len(ours) <= 1536*channels, path.name
            for c in range(channels):
                blocks = sorted(sum((x-y)**2 for x, y in zip(ours[i+c:i+256*channels:channels], theirs[i+c:i+256*channels:channels]))/256
                                for i in range(0, count-256*channels+1, 256*channels))
                # FFmpeg mixes up the channels of a few blocks, so leave out the worst.
                error = 10*math.log10(max(1e-20, blocks[len(blocks)*9//10]))
                assert error < limits, (path.name, c, round(error))
            self.seeks(path)
        if self.args.samples:
            pinned = dict(line.split()[::-1] for line in (Path(__file__).parent/'dolby-samples.sha256').read_text().splitlines())
            for file_name, limits in SAMPLES.items():
                path = self.args.samples/file_name
                assert hashlib.sha256(path.read_bytes()).hexdigest() == pinned[file_name], file_name
                yield lambda path=path, limits=limits: sample(path, limits)

    def changes(self):
        def runs(path, *at):
            rows = [line.split() for line in run(self.args.reader, '--formats', path, *at).decode().splitlines()]
            return [(int(a[0]), int(a[1]), int(a[2]), int(b[0])) for a, b in zip(rows[::2], rows[1::2])]

        def change(name, parts, copy, options):
            joined, alone, at = self.root/f'changes-{name}', [], 0
            for i, (layout, rate) in enumerate(parts):
                shift = [] if copy else ['-output_ts_offset', f'{10+at:.6f}']
                alone.append(self.make(f'part{i}-{name}', self.signal(layout, 1.152, rate), *options, *shift))
                at += 1.152
            joined.write_bytes(b''.join(path.read_bytes() for path in alone))
            if copy == 'mkv':
                joined = self.convert(joined, f'changes-{name}.mkv', '-c', 'copy')
            found, pieces = runs(joined), [runs(path) for path in alone]
            assert [row[1:3] for row in found] == [p[0][1:3] for p in pieces] and all(len(p) == 1 for p in pieces), (name, found, pieces)
            # The sound goes on without a gap. In a transport stream, the encoder delay of a part
            # overlaps the part before it and is cut.
            begin = 0
            for row, piece in zip(found, pieces):
                assert abs(row[0]-begin) <= 2 and 0 <= piece[0][3]-row[3] <= (0 if copy else 1152), (name, found, pieces)
                begin = row[0]+row[3]*1000/row[1]
            whole, sounds, at = array.array('f', self.decode(joined)), [array.array('f', self.decode(path)) for path in alone], 0
            for i, (row, sound) in enumerate(zip(found, sounds)):
                width = bin(row[2]).count('1')
                mine = whole[at:at+row[3]*width]
                at += row[3]*width
                mine = mine[512*width if i else 0:]
                assert max(abs(a-b) for a, b in zip(mine, sound[len(sound)-len(mine):])) < 1e-4, (name, i)
            assert at == len(whole), (name, at, len(whole))
            for ms in (at for at in (700, 1500, 1200, 2600, 100) if at < begin):
                left = runs(joined, ms)
                expected = [row for row in found if row[0]+row[3]*1000/row[1] > ms+30]
                assert [row[1:3] for row in left][-len(expected):] == [row[1:3] for row in expected] and abs(left[0][0]-ms) <= 1, (name, ms, left)
                part = array.array('f', self.decode(joined, '--audio', ms))
                assert max(abs(a-b) for a, b in zip(part[8192:], whole[len(whole)-len(part)+8192:])) < 1e-4, (name, ms)
            return joined

        surround = [('stereo', 48000), ('5.1(side)', 48000), ('stereo', 48000)]
        numbered = [('stereo', 48000), ('5.1', 48000), ('stereo', 48000)]
        plain = [('mono', 48000), ('stereo', 48000), ('mono', 48000)]
        for name, parts, copy, options in (
                ('ac3.ts', surround, '', ['-c:a', 'ac3', '-b:a', '448k']), ('ac3.ac3', surround, 'raw', ['-c:a', 'ac3', '-b:a', '448k']),
                ('ac3-copy.ac3', surround, 'mkv', ['-c:a', 'ac3', '-b:a', '448k']), ('ac3-rate.ts', [('stereo', 48000), ('5.1(side)', 32000)], '', ['-c:a', 'ac3']),
                ('eac3.ts', surround, '', ['-c:a', 'eac3', '-b:a', '448k']), ('aac.ts', numbered, '', ['-c:a', 'aac', '-aac_pns', '0']),
                ('aac.aac', numbered, 'raw', ['-c:a', 'aac', '-aac_pns', '0']), ('mp2.ts', plain, '', ['-c:a', 'mp2']), ('mp2.mp2', plain, 'raw', ['-c:a', 'mp2']),
                ('mp3.ts', plain, '', ['-c:a', 'libmp3lame'])):
            yield lambda name=name, parts=parts, copy=copy, options=options: change(name, parts, copy, options)

        def header():
            path = self.make('header.aac', self.signal('stereo'), '-c:a', 'aac')
            data, places = bytearray(path.read_bytes()), []
            for at in range(len(data)-4):
                if data[at:at+3] == b'\xff\xf1\x4c':
                    places.append(at)
            data[places[len(places)//2]+2] = 0x4d
            stream = self.convert(path, 'header.ts', '-c', 'copy')
            path.write_bytes(data)
            assert len(runs(path)) == 1, runs(path)
            data = bytearray(stream.read_bytes())
            places = [at for at in range(len(data)//2) if data[at:at+3] == b'\xff\xf1\x4c']
            data[places[-1]+2] = 0x4d
            stream.write_bytes(data)
            assert len(runs(stream)) == 1, runs(stream)
        yield header

    def allocations(self):
        def twice(name, layout, *options):
            path = self.make(name, self.signal(layout), *options)
            counts = []
            for mode in ('--once', '--twice'):
                trace = self.root/f'{name}{mode}.jsonl'
                run(self.args.reader, mode, path, env=dict(os.environ, YUGO_TRACE=str(trace)))
                events = map(json.loads, trace.read_text().splitlines())
                counts.append(next(e['value'] for e in events if e.get('name') == 'allocations'))
            assert counts[0] == counts[1], (name, counts)
        for name, layout, options in (
                ('flac.flac', '5.1', ['-c:a', 'flac']), ('alac.m4a', '5.1', ['-c:a', 'alac']), ('mp2.mp2', 'stereo', ['-c:a', 'mp2']),
                ('ac3.ac3', '5.1(side)', ['-c:a', 'ac3']), ('eac3.eac3', '5.1(side)', ['-c:a', 'eac3']), ('aac.m4a', '5.1', ['-c:a', 'aac'])):
            yield lambda name=name, layout=layout, options=options: twice(name, layout, *options)

    def has(self, encoder):
        return f' {encoder} ' in run(self.args.ffmpeg, '-hide_banner', '-encoders').decode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', default='ffmpeg')
    parser.add_argument('--ffprobe', default='ffprobe')
    parser.add_argument('--reader', required=True, type=Path)
    parser.add_argument('--remux', type=Path)
    parser.add_argument('--vorbis', help='vorbis_reference, which also encodes')
    parser.add_argument('--samples', type=Path, help='folder with AC-3 and E-AC-3 files from FFmpeg\'s test suite')
    parser.add_argument('--group', action='append')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        suite = Suite(args, Path(folder))
        for group in args.group or ['lossless', 'layers', 'surround', 'dolby', 'changes']:
            jobs = list(getattr(suite, group)())
            with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
                done = [pool.submit(job) for job in jobs]
            failed = [job.exception() for job in done if job.exception()]
            for error in failed:
                print(f'{group}: {type(error).__name__}: {str(error)[:300]}')
            if failed:
                raise failed[0]
            print(f'{group}: {len(jobs)} checks passed')


if __name__ == '__main__':
    main()
