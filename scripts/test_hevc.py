#!/usr/bin/env python3
"""H.265 scaling lists, tiles, dependent slice segments and raw blocks, compared with FFmpeg.

x265 writes few of these, so this writes its own streams: random coding blocks with prediction
modes, motion, QP changes, filters and one coefficient per block, in random tiles and slices."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
from pathlib import Path
import random
import re
import subprocess
import tempfile

from probe_status import INVALID_INPUT, UNSUPPORTED


def run(*args):
    result = subprocess.run(list(map(str, args)), capture_output=True, timeout=300)
    assert result.returncode == 0 and not result.stderr, (args, result.returncode, result.stderr[-600:])
    return result.stdout


SOURCE = Path(__file__).resolve().parent.parent/'src/codecs'


def table(path, name):
    text = (SOURCE/path).read_text()
    return [int(v) for v in re.findall(r'-?\d+', text.split(f'let {name}: [')[1].split('= [')[1].split(']')[0])]


INIT = table('hevc/hevc_tables.yugo', 'init_values')
RANGE = table('common/cabac_tables.yugo', 'lps_range')
NEXT = table('common/cabac_tables.yugo', 'next_state')
AT = {m[1]: int(m[2]) for m in re.finditer(r'public let (\w+): Int = (\d+)', (SOURCE/'hevc/hevc_tables.yugo').read_text())}


def ue(value):
    digits = f'{value+1:b}'
    return '0'*(len(digits)-1)+digits


def se(value):
    return ue(2*abs(value)-(value > 0))


def packed(bits):
    bits += '0'*(-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits)//8, 'big')


def escaped(raw):
    out, zeros = bytearray(), 0
    for value in raw:
        if zeros == 2 and value <= 3:
            out.append(3)
            zeros = 0
        out.append(value)
        zeros = zeros+1 if value == 0 else 0
    return bytes(out)


def nal(kind, bits, body=b''):
    return b'\0\0\0\1'+bytes([kind << 1, 1])+escaped(packed(bits+'1')+body)


class Cabac:

    def __init__(self, qp, kind, states=None):
        self.out, self.states = [], list(states or [])
        self.start()
        if states:
            return
        for v in INIT[154*kind:154*(kind+1)]:
            pre = min(126, max(1, ((((v >> 4)*5-45)*min(51, max(0, qp))) >> 4)+(v & 15)*8-16))
            self.states.append((63-pre)*2 if pre < 64 else (pre-64)*2+1)

    def start(self):
        self.low, self.range, self.waiting, self.first = 0, 510, 0, True

    def raw(self, bits):
        self.out += [0]*(-len(self.out) % 8)+[int(b) for b in bits]
        self.start()

    def put(self, bit):
        if self.first:
            self.first = False
        else:
            self.out.append(bit)
        self.out += [1-bit]*self.waiting
        self.waiting = 0

    def shift(self):
        while self.range < 256:
            self.range *= 2
            self.carry()

    def carry(self):
        if self.low < 256:
            self.put(0)
        elif self.low >= 512:
            self.low -= 512
            self.put(1)
        else:
            self.low -= 256
            self.waiting += 1
        self.low *= 2

    def bin(self, context, bit):
        state = self.states[context]
        lps = RANGE[(state >> 1)*4+((self.range >> 6) & 3)]
        self.range -= lps
        if bit != state & 1:
            self.low += self.range
            self.range = lps
        self.states[context] = NEXT[2*state+(bit != state & 1)]
        self.shift()

    def bits(self, value, count):
        for i in reversed(range(count)):
            self.low = 2*self.low+(self.range if value >> i & 1 else 0)
            if self.low >= 1024:
                self.put(1)
                self.low -= 1024
            elif self.low < 512:
                self.put(0)
            else:
                self.low -= 512
                self.waiting += 1

    def ones(self, value, most):
        self.bits((1 << value)-1, value)
        if value < most:
            self.bits(0, 1)

    def golomb(self, value, k):
        while value >= 1 << k:
            self.bits(1, 1)
            value -= 1 << k
            k += 1
        self.bits(0, 1)
        self.bits(value, k)

    def end(self, bit):
        self.range -= 2
        if not bit:
            return self.shift()
        self.low += self.range
        self.range = 2
        self.shift()
        self.put(self.low >> 9 & 1)
        self.out += [self.low >> 8 & 1, 1]

    def data(self):
        return packed(''.join(map(str, self.out)))


class Stream:
    def __init__(self, seed, width, height, ctb, depth=8, columns=(), rows=(), uniform=False, across_tiles=True, slices='mixed',
                 lists=None, skip=False, strict=False, wavefronts=False, dependent=None, raw=None):
        self.random = random.Random(seed)
        self.width, self.height, self.ctb, self.depth, self.slices, self.skip = width, height, ctb, depth, slices, skip
        # FFmpeg 8 differs from the standard, and from video hardware, in three cases: SAO beside a later slice
        # with another loop filter flag, and chroma SAO in blocks of 16 or where raw samples have to stay as
        # they are. STRICT streams have all of them.
        self.strict = strict
        self.wavefronts, self.dependent, self.raw = wavefronts, dependent, raw
        self.max_tb = min(5, ctb)
        self.cols, self.lines = -(-width >> ctb), -(-height >> ctb)
        self.sao, self.qp_depth, self.across = True, self.random.randrange(ctb-2), self.random.random() < 0.7
        if uniform:
            columns = [self.cols*(i+1)//columns-self.cols*i//columns for i in range(columns)]
            rows = [self.lines*(i+1)//rows-self.lines*i//rows for i in range(rows)]
        self.columns, self.rows = list(columns) or [self.cols], list(rows) or [self.lines]
        assert sum(self.columns) == self.cols and sum(self.rows) == self.lines
        self.tiles = []
        for j, h in enumerate(self.rows):
            for i, w in enumerate(self.columns):
                x, y = sum(self.columns[:i]), sum(self.rows[:j])
                self.tiles.append([b*self.cols+a for b in range(y, y+h) for a in range(x, x+w)])
        self.tile_of = {at: i for i, tile in enumerate(self.tiles) for at in tile}
        self.order = 0
        profile = f'{1 if depth == 8 else 2:08b}'+('01' if depth == 8 else '001').ljust(32, '0')+'1001'+'0'*44+f'{153:08b}'
        limits = '0'+ue(5)+ue(0)*2
        vps = '000011'+'0'*6+'0001'+'1'*16+profile+limits+'000000'+ue(0)+'00'
        sps = '00000001'+profile+ue(0)+ue(1)+ue(width)+ue(height)+'0'+ue(depth-8)*2+ue(4)+limits
        sps += ue(0)+ue(ctb-3)+ue(0)+ue(self.max_tb-2)+ue(0)*2
        sps += '0' if lists is None else '1'+('1'+lists[0] if lists[0] else '0')
        sps += '0'+str(int(self.sao))+('1'+f'{raw[0]-1:04b}{raw[1]-1:04b}'+ue(0)+ue(self.max_tb-3)+str(int(raw[2])) if raw else '0')
        sps += ue(0)+'0'+'11'+'00'
        pps = ue(0)*2+str(int(bool(dependent)))+'0'*6+ue(0)*2+se(0)+'0'+str(int(skip))+'1'+ue(self.qp_depth)+se(2)+se(-3)+'0000'
        pps += str(int(len(self.tiles) > 1))+str(int(wavefronts))
        if len(self.tiles) > 1:
            pps += ue(len(self.columns)-1)+ue(len(self.rows)-1)+str(int(uniform))
            if not uniform:
                pps += ''.join(ue(n-1) for n in self.columns[:-1]+self.rows[:-1])
            pps += str(int(across_tiles))
        pps += str(int(self.across))+'0'+('1'+lists[1] if lists and lists[1] else '0')+'0'+ue(0)+'00'
        self.parameters = nal(34, pps)
        self.data = nal(32, vps)+nal(33, sps)+self.parameters

    def plan(self):
        slices, tile = [], 0
        while tile < len(self.tiles):
            whole = self.tiles[tile]
            if self.slices == 'one':
                slices.append(self.tiles)
                break
            count = self.random.randint(1, 4) if self.slices == 'mixed' else 1
            if len(whole) > 1 and count == 1 and self.slices == 'mixed':
                cuts = sorted({0, *(self.random.randrange(1, len(whole)) for _ in range(self.random.randint(1, 3)))})
                if self.wavefronts:
                    cuts = sorted({*cuts, *(-(-a//self.cols)*self.cols for a in cuts)}-{len(whole)})
                slices += [[whole[a:b]] for a, b in zip(cuts, cuts[1:]+[len(whole)])]
            else:
                slices.append(self.tiles[tile:tile+count])
            tile += count
        return slices

    def segments(self, parts):
        r, segments, whole = self.random, [], True
        for part in parts:
            rows = [part]
            if self.wavefronts:
                rows = [[at for at in part if at//self.cols == row] for row in range(part[0]//self.cols, part[-1]//self.cols+1)]
            pieces = []
            for row in rows:
                cuts = [0]
                if self.dependent == 'any' and len(row) > 1 and r.random() < 0.5:
                    cuts = sorted({0, *(r.randrange(1, len(row)) for _ in range(r.randint(1, 3)))})
                pieces += [(row[a:b], a > 0) for a, b in zip(cuts, cuts[1:]+[len(row)])]
            starts = [cut or bool(self.dependent) and r.random() < 0.5 for _, cut in pieces]
            alone = any(starts[1:])
            for i, (piece, cut) in enumerate(pieces):
                before = segments[-1][0][0] if segments else 0
                inside = self.wavefronts and before % self.cols != 0
                if not segments or starts[i] or inside or (i == 0 and (alone or not whole)):
                    segments.append([])
                segments[-1].append(piece)
            whole = not alone
        return segments

    def picture(self):
        first, intra = True, self.order == 0
        across = self.random.randrange(2)
        self.deep = [[0]*(self.width//8) for _ in range(self.height//8)]
        self.skipped = [[False]*(self.width//8) for _ in range(self.height//8)]
        self.owner = [None]*(self.cols*self.lines)
        for number, parts in enumerate(self.plan()):
            qp, self.merges = self.random.randint(12, 40), self.random.randint(1, 5)
            header = str(int(first))+('0' if intra else '')+ue(0)
            if not first:
                header += ('0' if self.dependent else '')+self.address(parts[0][0])
            header += ue(2 if intra else 1)
            if not intra:
                header += f'{self.order & 255:08b}'+'0'+ue(1)+ue(0)*2+'1'+'1'
            header += '11'+('' if intra else '0'+ue(5-self.merges))+se(qp-26)
            if self.across:
                header += str(self.random.randrange(2) if self.strict else across)
            for index, streams in enumerate(self.segments(parts)):
                if index:
                    header = '0'+('0' if intra else '')+ue(0)+'1'+self.address(streams[0][0])
                bodies = []
                for i, part in enumerate(streams):
                    # The contexts go on in a dependent slice segment, unless a tile or a row starts.
                    states = self.coder.states if index and i == 0 else None
                    if part[0] == self.tiles[self.tile_of[part[0]]][0]:
                        states = None
                    elif self.wavefronts and part[0] % self.cols == 0 and (index or i):
                        states = self.above if self.cols > 1 else None
                    self.coder = Cabac(qp, 0 if intra else 1, states)
                    for j, at in enumerate(part):
                        self.owner[at] = (number, self.tile_of[at])
                        self.block(at, intra)
                        if at % self.cols == 1:
                            self.above = list(self.coder.states)
                        last = i == len(streams)-1 and j == len(part)-1
                        self.coder.end(int(last))
                    if not last:
                        self.coder.end(1)
                    bodies.append(self.coder.data())
                if len(self.tiles) > 1 or self.wavefronts:
                    header += ue(len(bodies)-1)
                    sizes = [len(escaped(b))-1 for b in bodies[:-1]]
                    if sizes:
                        width = max(1, max(sizes).bit_length())
                        header += ue(width-1)+''.join(f'{n:0{width}b}' for n in sizes)
                self.data += nal(20 if intra else 1, header, b''.join(bodies))
            first = False
        self.order += 1

    def address(self, at):
        return f'{at:0{(self.cols*self.lines-1).bit_length()}b}'

    def near(self, x, y, dx, dy):
        a, b = x+dx, y+dy
        if a < 0 or b < 0:
            return False
        n = self.ctb
        return self.owner[(b >> n)*self.cols+(a >> n)] == self.owner[(y >> n)*self.cols+(x >> n)]

    def block(self, at, intra):
        c, r = self.coder, self.random
        x, y = (at % self.cols) << self.ctb, (at//self.cols) << self.ctb
        merged = False
        for dx, dy in ((-1, 0), (0, -1)):
            if not merged and self.near(x, y, dx, dy):
                merged = r.random() < 0.4
                c.bin(AT['sao_merge'], int(merged))
        if not merged:
            most = (1 << (self.depth-5))-1
            for k in range(3):
                if k < 2:
                    kind = r.randrange(3) if k == 0 or self.strict or (self.ctb > 4 and not (self.raw and self.raw[2])) else 0
                    c.bin(AT['sao_type'], int(kind > 0))
                    if kind:
                        c.bits(kind-1, 1)
                if not kind:
                    continue
                values = [r.choice((0, 1, 3, most)) for _ in range(4)]
                for v in values:
                    c.ones(v, most)
                if kind == 1:
                    for v in values:
                        if v:
                            c.bits(r.randrange(2), 1)
                    c.bits(r.randrange(32), 5)
                elif k < 2:
                    c.bits(r.randrange(4), 2)
        self.tree(x, y, self.ctb, 0, intra)

    def tree(self, x, y, log, depth, intra):
        n = 1 << log
        inside = x+n <= self.width and y+n <= self.height
        split = not inside
        if inside and log > 3:
            split = self.random.random() < 0.6 or (log > 5 and intra)
            more = [self.near(x, y, dx, dy) and self.deep[(y+dy)//8][(x+dx)//8] > depth for dx, dy in ((-1, 0), (0, -1))]
            self.coder.bin(AT['split_cu']+sum(more), int(split))
        if log >= self.ctb-self.qp_depth:
            self.pending = True
        if not split:
            return self.unit(x, y, log, depth, intra)
        for i in range(4):
            a, b = x+(i & 1)*n//2, y+(i >> 1)*n//2
            if a < self.width and b < self.height:
                self.tree(a, b, log-1, depth+1, intra)

    def unit(self, x, y, log, depth, intra):
        c, r = self.coder, self.random
        skip = False
        if not intra:
            near = [self.near(x, y, dx, dy) and self.skipped[(y+dy)//8][(x+dx)//8] for dx, dy in ((-1, 0), (0, -1))]
            skip = log > 5 or r.random() < 0.4
            c.bin(AT['skip_cu']+sum(near), int(skip))
        for b in range(y//8, (y+(1 << log))//8):
            for a in range(x//8, (x+(1 << log))//8):
                self.deep[b][a], self.skipped[b][a] = depth, skip
        if skip:
            return self.merge()
        inter = not intra and r.random() < 0.7
        if not intra:
            c.bin(AT['pred_mode'], int(not inter))
        if inter:
            c.bin(AT['part'], 1)
            merge = r.random() < 0.4
            c.bin(AT['merge'], int(merge))
            if merge:
                self.merge()
            else:
                self.motion()
                rest = r.random() < 0.5
                c.bin(AT['root_cbf'], int(rest))
                if not rest:
                    return
        else:
            if log == 3:
                c.bin(AT['part'], 1)
            if self.raw:
                uncoded = r.random() < 0.25
                c.end(int(uncoded))
                if uncoded:
                    bits, spread = '', r.choice((0, 1, 8))
                    for k in range(3):
                        size, middle = self.raw[k > 0], r.getrandbits(self.raw[k > 0])
                        for _ in range(1 << 2*(log-(k > 0))):
                            bits += f'{min((1 << size)-1, max(0, middle+r.randint(-spread, spread))):0{size}b}'
                    return c.raw(bits)
            likely = r.random() < 0.5
            c.bin(AT['prev_mode'], int(likely))
            if likely:
                c.ones(r.randrange(3), 2)
            else:
                c.bits(r.randrange(32), 5)
            other = r.random() < 0.3
            c.bin(AT['chroma_mode'], int(other))
            if other:
                c.bits(r.randrange(4), 2)
        coded = [r.random() < 0.4 for _ in range(3)]
        for k in (1, 2):
            c.bin(AT['cbf_c'], int(coded[k]))
        if not inter or coded[1] or coded[2]:
            c.bin(AT['cbf_y']+1, int(coded[0]))
        else:
            coded[0] = True
        if any(coded) and self.pending:
            self.pending = False
            delta = r.choice((0, 0, 1, -1, 4, -4, 9, -9))
            for i in range(min(5, abs(delta))):
                c.bin(AT['delta_qp']+min(i, 1), 1)
            if abs(delta) < 5:
                c.bin(AT['delta_qp']+min(1, abs(delta)), 0)
            else:
                c.golomb(abs(delta)-5, 0)
            if delta:
                c.bits(int(delta < 0), 1)
        for k in range(3):
            if coded[k]:
                self.residual(log if k == 0 else log-1, k > 0)

    def merge(self):
        if self.merges > 1:
            choice = self.random.randrange(self.merges)
            self.coder.bin(AT['merge_idx'], int(choice > 0))
            if choice:
                self.coder.ones(choice-1, self.merges-2)

    def motion(self):
        c, r = self.coder, self.random
        d = [r.choice((0, 1, -1, r.randint(-40, 40))) for _ in range(2)]
        for v in d:
            c.bin(AT['mvd'], int(v != 0))
        for v in d:
            if v:
                c.bin(AT['mvd']+1, int(abs(v) > 1))
        for v in d:
            if abs(v) > 1:
                c.golomb(abs(v)-2, 1)
            if v:
                c.bits(int(v < 0), 1)
        c.bin(AT['mvp'], r.randrange(2))

    def residual(self, log, chroma):
        c, r = self.coder, self.random
        if self.skip and log == 2:
            c.bin(AT['skip_tu']+chroma, r.randrange(2))
        offset = 15 if chroma else 3*(log-2)+((log-1) >> 2)
        for name in ('last_x', 'last_y'):
            c.bin(AT[name]+offset, 0)
        level = r.choice((1, 1, 2, 3, 5, 12, 30))
        c.bin(AT['greater_one']+1+16*chroma, int(level > 1))
        if level > 1:
            c.bin(AT['greater_two']+4*chroma, int(level > 2))
        c.bits(r.randrange(2), 1)
        if level > 2:
            rest = level-3
            if rest < 3:
                c.ones(rest, 4)
            else:
                k = (rest-2).bit_length()-1
                c.ones(3+k, 99)
                c.bits(rest-2-(1 << k), k)


def mux(args, root, name, data):
    annex = root/f'{name}.hevc'
    annex.write_bytes(data)
    movie = annex.with_suffix('.mp4')
    run(args.ffmpeg, '-v', 'fatal', '-r', '24', '-i', annex, '-c', 'copy', '-tag:v', 'hev1',
        '-bsf:v', 'setts=pts=N:dts=N:duration=1:time_base=1/24', '-video_track_timescale', '24', movie)
    return movie


def compare(args, movie, size, count):
    want = run(args.ffmpeg, '-v', 'error', '-xerror', '-i', movie, '-fps_mode', 'passthrough', '-f', 'rawvideo', '-')
    got = run(args.video, movie)
    assert len(want) == size*count and len(got) == len(want), (movie.name, len(got), len(want))
    for i in range(count):
        assert got[i*size:(i+1)*size] == want[i*size:(i+1)*size], (movie.name, 'picture', i)


def written(args, root, name, pictures, damage=0, **options):
    stream = Stream(name, **options)
    for _ in range(pictures):
        stream.picture()
    movie = mux(args, root, name, stream.data)
    compare(args, movie, stream.width*stream.height*3//2*(1 if stream.depth == 8 else 2), pictures)
    if damage:
        data, rnd = movie.read_bytes(), random.Random(name)
        begin = data.index(b'mdat')+4
        for i in range(damage):
            bad = bytearray(data)
            for _ in range(rnd.choice((1, 3, 20))):
                bad[rnd.randrange(begin+100, begin+len(stream.data))] ^= 1 << rnd.randrange(8)
            path = root/f'{name}-damaged-{i}.mp4'
            path.write_bytes(bad)
            result = subprocess.run([args.video, path], capture_output=True, timeout=90)
            assert result.returncode in (0, INVALID_INPUT, UNSUPPORTED), (path.name, result.returncode, result.stderr[-400:])
            path.unlink()
    return movie


STRICT = (
    (dict(width=256, height=192, ctb=4, depth=10, slices='one'),
     '24da3c74bb81f5318a78c6ccf996e5ff24f40e06e4b4fc657925b92ec2767b75',
     '36005e3f6ae05a820139aa287d91a648b52d1c47a1a83bdd1a396a46d56025d1'),
    (dict(width=256, height=192, ctb=4),
     'b0d153087af4b036a9affea1a19fb706e4c4b0ea0dc36b56781eb7fc2809480f',
     'd790ae54f961f7aef61fbc2bd90d6600f2c746afc93d502e908435bb2164747e'),
    (dict(width=768, height=256, ctb=4, columns=(16, 32), rows=(4, 12), slices='tiles'),
     'a60430acb251617f41ce97b7749200eca4a544a6626ffeafc20e034ee8ca9af9',
     'f1b334de43a1a28b468c3620a30ec640cbbb11bff0da45ec5046dd7d2060ebf0'),
    (dict(width=768, height=256, ctb=5, columns=(9, 15), rows=(2, 3, 3), slices='tiles'),
     'd473682c1a5fd62e7160f00a3643e7e88904d408c88cf1343cce4437039c24c8',
     '9ab6069697e058e75e41bdb25729a2fd6302fb87d187944595fdb1612a523597'),
    (dict(width=256, height=192, ctb=5, raw=(8, 8, True)),
     'a953c3a96d5aba4ca57bb8358b3b1c45981506e48bbeac9ff6d8e09a5eb38ac8',
     '19ce097835da55199df426b7f949d65f09540aff417768fe872c778755945851'),
    (dict(width=256, height=192, ctb=6, depth=10, slices='one', dependent='any', wavefronts=True, raw=(9, 10, True)),
     '206aaaa882a1c3c10ed704c0d50b382ef68c6cbe1e78de6eb033c5fbf989816e',
     'a979bc4f7cbc03714687d18196af0ce2dc87527fb7cd58f493b1388607e0cf88'),
    (dict(width=768, height=256, ctb=4, columns=(16, 32), rows=(4, 12), dependent='any', raw=(5, 7, True)),
     '6d791a4bf97c88dce561363cb503f8382eccfe897e10a76efd430c2a6a181631',
     '309fa577ff424ba818f237ebe31df4070c16ac0e1d0232eac463b34d92433718'),
)


def strict(args, root):
    for i, (options, *want) in enumerate(STRICT):
        stream = Stream(f'strict-{i}', strict=True, **options)
        for _ in range(4):
            stream.picture()
        pictures = run(args.video, mux(args, root, f'strict-{i}', stream.data))
        got = [hashlib.sha256(data).hexdigest() for data in (stream.data, pictures)]
        assert got == want, (i, got)
    print(f'{len(STRICT)} streams that FFmpeg decodes differently match')


def refused(args, root):
    def stream(**options):
        return Stream('refused', **{**dict(width=208, height=144, ctb=4, columns=(8, 5), rows=(5, 4)), **options})
    good = stream()
    good.picture()
    data = mux(args, root, 'refused', good.data).read_bytes()
    for code, options in (
        (INVALID_INPUT, dict(columns=(13, 0))),
        (INVALID_INPUT, dict(columns=(15, -2))),
        (INVALID_INPUT, dict(rows=(6, 3))),
        (UNSUPPORTED, dict(wavefronts=True)),
    ):
        old, new = good.parameters[4:], stream(**options).parameters[4:]
        assert len(old) == len(new) and old != new and data.count(old) >= 1
        path = root/'refused.mp4'
        path.write_bytes(data.replace(old, new))
        result = subprocess.run([args.video, path], capture_output=True, timeout=90)
        assert result.returncode == code, (options, result.returncode, len(result.stdout))
    print('Impossible tiles are refused')


def segments(args, root, pool):
    small = dict(width=208, height=144)
    shapes = (dict(small, ctb=4), dict(small, ctb=5, depth=10), dict(small, ctb=6), dict(small, ctb=4, columns=(3, 1, 9), rows=(4, 5)),
              dict(small, ctb=5, columns=2, rows=3, uniform=True, across_tiles=False, depth=10))
    thin = (dict(width=64, height=264, ctb=6), dict(width=16, height=136, ctb=4), dict(width=128, height=264, ctb=6, depth=10))
    options = []
    for shape in shapes:
        tiled = 'columns' in shape
        for slices in ('one', 'mixed'):
            for dependent, wavefronts in (('any', False), ('rows', True), ('any', True), (None, True)):
                if not (tiled and wavefronts):
                    options.append(dict(shape, slices=slices, dependent=dependent, wavefronts=wavefronts))
    options += [dict(shape, slices=slices, dependent='any', wavefronts=wavefronts) for shape in thin for slices in ('one', 'mixed') for wavefronts in (False, True)]
    raws = ((8, 8, False), (8, 8, True), (5, 7, False), (1, 3, True), (7, 4, True))
    options = [dict(o, raw=raws[i % len(raws)] if i % 3 else None) for i, o in enumerate(options)]
    options += [dict(small, ctb=c, depth=10, raw=raw) for c in (4, 5, 6) for raw in ((10, 10, False), (9, 10, True))]
    jobs = [pool.submit(written, args, root, f'segments-{i}', 5, damage=2, **o) for i, o in enumerate(options)]
    big = dict(width=1280, height=720)
    chains = (dict(big, ctb=5, slices='one', dependent='rows', wavefronts=True), dict(big, ctb=6, slices='one', dependent='any', wavefronts=True, raw=(8, 8, True)),
              dict(big, ctb=5, slices='mixed', dependent='any', wavefronts=True, depth=10, raw=(10, 9, False)), dict(big, ctb=4, slices='mixed', dependent='any'),
              dict(big, ctb=5, slices='mixed', dependent='any', columns=(7, 13, 20), rows=(3, 20), raw=(8, 7, True)))
    for job in [pool.submit(written, args, root, f'segments-chain-{i}', 7, damage=2, **o) for i, o in enumerate(chains)]:
        run(args.video, '--check-hevc-groups', job.result())
    for job in jobs:
        job.result()
    print(f'{len(jobs)+len(chains)} streams with dependent slice segments, wavefronts and raw blocks match')


def random_lists(seed):
    r, bits = random.Random(seed), ''
    for size in range(4):
        for matrix in range(0, 6, 3 if size == 3 else 1):
            how = r.randrange(4)
            if how == 0:
                bits += '0'+ue(0)
            elif how == 1 and matrix:
                bits += '0'+ue(r.randint(1, matrix//(3 if size == 3 else 1)))
            else:
                bits, last = bits+'1', 8
                for i in range((size > 1)+min(64, 16 << 2*size)):
                    value = r.choice((max(1, last-3), min(255, last+5), r.randint(1, 255)))
                    if size > 1 and i == 0:
                        bits += se(value-8)
                    else:
                        bits += se((value-last+128) % 256-128)
                    last = value
    return bits


def tiles(args, root, pool):
    grids = (dict(width=208, height=144, ctb=4, columns=(3, 1, 9), rows=(4, 5)), dict(width=200, height=136, ctb=4, columns=3, rows=2, uniform=True),
             dict(width=328, height=264, ctb=5, columns=(1, 2, 3, 5), rows=(1, 1, 7)), dict(width=400, height=272, ctb=6, columns=(2, 5), rows=(3, 2)),
             dict(width=264, height=72, ctb=4, columns=17, rows=1, uniform=True), dict(width=72, height=264, ctb=4, columns=1, rows=9, uniform=True),
             dict(width=256, height=192, ctb=4))
    jobs = []
    for i, grid in enumerate(grids):
        for slices in ('one', 'tiles', 'mixed'):
            for across in (False, True):
                name = f'tiles-{i}-{slices}-{"over" if across else "within"}'
                jobs.append(pool.submit(written, args, root, name, 5, damage=2, depth=8+2*(i % 2), across_tiles=across, slices=slices, skip=i % 3 == 0, **grid))
    for job in jobs:
        job.result()
    big = (('columns', dict(width=1280, height=720, ctb=5, columns=(7, 13, 20), rows=(23,), slices='one')),
           ('grid', dict(width=1280, height=720, ctb=4, columns=4, rows=3, uniform=True, slices='mixed', across_tiles=False)),
           ('ten', dict(width=1280, height=720, ctb=6, columns=(9, 11), rows=(1, 8, 3), slices='tiles', depth=10)))
    for job in [pool.submit(written, args, root, 'chain-'+name, 7, damage=2, **options) for name, options in big]:
        run(args.video, '--check-hevc-groups', job.result())
    print(f'{len(jobs)+len(big)} streams with random tiles and slices match, and {2*(len(jobs)+len(big))} damaged ones end')


def lists(args, root, pool):
    jobs = []
    for i, (sequence, picture) in enumerate(((None, None), ('a', None), (None, 'b'), ('c', 'd'))):
        for ctb, depth in ((4, 8), (6, 10)):
            syntax = [random_lists(v+str(ctb)) if v else '' for v in (sequence, picture)]
            jobs.append(pool.submit(written, args, root, f'lists-{i}-{depth}', 4, width=208, height=144, ctb=ctb, depth=depth,
                                    columns=2, rows=2, uniform=True, lists=syntax, skip=i % 2 == 0))
    names = [f'{kind}{size}X{size}_{plane}' for size in (4, 8, 16, 32) for kind in ('INTRA', 'INTER')
             for plane in ('LUMA', 'CHROMAU', 'CHROMAV')]
    custom, rnd = root/'lists.txt', random.Random(265)
    lines = []
    for name in names:
        values = [rnd.choice((1, 16, 60, 255, rnd.randint(1, 255))) for _ in range(16 if '4X4' in name else 64)]
        lines.append(f'{name} =\n'+', '.join(map(str, values))+',\n')
        if '16X16' in name or '32X32' in name:
            lines.append(f'{name}_DC =\n{rnd.randint(1, 255)}\n')
    custom.write_text('\n'.join(lines))

    def encoded(name, pixels, choice, options):
        movie = root/f'x265-{name}.mp4'
        run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=416x240:rate=24,noise=alls=20:allf=t', '-frames:v', '12',
            '-pix_fmt', pixels, '-c:v', 'libx265', '-tag:v', 'hvc1', '-x265-params', f'log-level=error:pools=1:frame-threads=1:scaling-list={choice}:{options}', movie)
        compare(args, movie, 416*240*3//2*(1 if pixels == 'yuv420p' else 2), 12)
    for name, pixels, choice, options in (('default', 'yuv420p', 'default', 'crf=18:tskip=1'), ('high', 'yuv420p', custom, 'qp=2:tskip=1:tu-intra-depth=3'),
                                          ('low', 'yuv420p', custom, 'qp=44:bframes=3'), ('ten', 'yuv420p10le', custom, 'qp=12:bframes=2:rdoq-level=0'),
                                          ('lossless', 'yuv420p', custom, 'cu-lossless=1:rd=4:crf=8')):
        jobs.append(pool.submit(encoded, name, pixels, choice, options))
    for job in jobs:
        job.result()
    print(f'{len(jobs)} streams with scaling lists match')


def vectors(args, root, pool):
    def check(line):
        digest, name = line.split()
        path = args.vectors/name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        movie = mux(args, root, path.stem, path.read_bytes())
        size, want = 0, Counter()
        for row in run(args.ffmpeg, '-v', 'quiet', '-i', path, '-fps_mode', 'passthrough', '-noautoscale', '-f', 'framemd5', '-').decode().splitlines():
            if row and row[0] != '#':
                fields = row.split(',')
                size = int(fields[4])
                want[fields[5].strip()] += 1
        got = run(args.video, movie)
        assert Counter(hashlib.md5(got[i:i+size]).hexdigest() for i in range(0, len(got), size)) == want, name
        movie.unlink()
    names = Path(__file__).with_name('hevc-vectors.sha256').read_text().splitlines()
    list(pool.map(check, names))
    print(f'{len(names)} public H.265 streams match')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for tool in ('ffmpeg', 'video'):
        parser.add_argument('--'+tool, required=True, type=Path)
    parser.add_argument('--vectors', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bulga-hevc-') as directory, ThreadPoolExecutor(args.jobs) as pool:
        root = Path(directory)
        strict(args, root)
        refused(args, root)
        tiles(args, root, pool)
        lists(args, root, pool)
        segments(args, root, pool)
        if args.vectors:
            vectors(args, root, pool)


if __name__ == '__main__':
    main()
