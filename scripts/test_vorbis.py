#!/usr/bin/env python3
"""Compare packet synthesis with libvorbis and exercise native Matroska playback."""
import argparse
import array
import hashlib
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from probe_status import INVALID_INPUT
from test_webm_opus import block, element, integer, ogg_packets, run


def framed(packets):
    return b''.join(struct.pack('>I', len(p)) + p for p in packets)


def fixture(reference, channels, rate, signal):
    return run([reference, '--fixture', channels, rate, signal])


def timings(binary, path):
    return [tuple(map(int, row.split())) for row in run([binary, '--benchmark', path]).splitlines()]


def compare(decoder, reference, path, packets):
    path.write_bytes(framed(packets))
    counts = [n for n, _ in timings(reference, path)]
    assert counts and counts[0] == 0
    assert [n for n, _ in timings(decoder, path)] == counts, path
    actual = array.array('f', run([decoder, '--pcm', path]))
    expected = array.array('f', run([reference, '--pcm', path]))
    channels = packets[0][11]
    assert len(actual) == len(expected) == sum(counts)*channels
    for c in range(channels):
        rms = math.sqrt(sum((x-y)**2 for x, y in zip(actual[c::channels], expected[c::channels])) /
                        max(1, sum(counts)))
        assert rms <= 1e-4, (path.name, c, rms)
    return counts


class Bits:
    def __init__(self):
        self.data = bytearray()
        self.pos = 0

    def put(self, value, width):
        for i in range(width):
            if self.pos % 8 == 0:
                self.data.append(0)
            self.data[-1] |= ((value >> i) & 1) << (self.pos % 8)
            self.pos += 1

    def fields(self, *pairs):
        for value, width in pairs:
            self.put(value, width)


def floor0_packets(kind, order):
    rate = 44100
    id_header = b'\x01vorbis' + struct.pack('<IBIiiiBB', 0, 1, rate, 0, 0, 0, 0x66, 1)
    tags = b'\x03vorbis' + bytes(8) + b'\x01'
    setup = Bits()
    setup.put(1, 8)
    setup.fields((0x564342, 24), (1, 16), (2, 24), (0, 1), (0, 1), (0, 5), (0, 5))
    setup.fields((2, 4), ((767 << 21) | (1 << 20), 32),
                 ((767 << 21) | (1 << 20), 32), (0, 4), (0, 1), (0, 1), (1, 1))
    setup.fields((0x564342, 24), (1, 16), (1, 24), (0, 1), (1, 1), (0, 1), (0, 4))
    setup.fields((0, 6), (0, 16), (0, 6), (0, 16))
    setup.fields((order, 8), (rate, 16), (16, 16), (5, 6), (48, 8), (0, 4), (0, 8))
    setup.fields((0, 6), (kind, 16), (0, 24), (32, 24), (7, 24), (0, 6), (0, 8),
                 (1, 3), (0, 1), (0, 8))
    setup.fields((0, 6), (0, 16), (0, 1), (0, 1), (0, 2), (0, 8), (0, 8), (0, 8))
    setup.fields((0, 6), (0, 1), (0, 16), (0, 16), (0, 8), (1, 1))
    audio = Bits()
    audio.fields((0, 1), (8, 5), (0, 1))
    for i in range(order):
        audio.put(i % 2, 1)
    for p in range(4):
        audio.fields((0, 1), (0x55 ^ p, 8))
    return [id_header, tags, b'\x05vorbis'+setup.data] + [bytes(audio.data)]*8


def codec_tests(args, root):
    for channels, rate, signal in [(1, 48000, 'tone'), (2, 44100, 'transitions'), (2, 32000, 'silence')]:
        packets = list(ogg_packets(fixture(args.reference, channels, rate, signal)))
        counts = compare(args.decoder, args.reference, root/(signal+'.bit'), packets)
        if signal == 'transitions':
            assert len(set(counts[1:])) >= 3
    for kind in range(3):
        for order in (3, 4):
            packets = floor0_packets(kind, order)
            compare(args.decoder, args.reference, root/f'lsp-{kind}-{order}.bit', packets)
    for bad in ([packets[0][:20], *packets[1:]], [packets[0], b'', *packets[2:]],
                [*packets[:2], packets[2][:15], *packets[3:]], [*packets[:3], b'\xff']):
        path = root/'invalid.bit'
        path.write_bytes(framed(bad))
        assert subprocess.run([args.decoder, '--pcm', path], capture_output=True).returncode == INVALID_INPUT
    if args.vectors:
        for row in Path(__file__).with_name('vorbis-vectors.sha256').read_text().splitlines():
            digest, name = row.split()
            data = (args.vectors/name).read_bytes()
            assert hashlib.sha256(data).hexdigest() == digest, name
            packets = list(ogg_packets(data))
            if name == 'one-entry-codebook-test.ogg':
                assert packets[-4:] == [b'']*4 and all(packets[:-4])
                empty = root/'empty-packet.bit'
                empty.write_bytes(framed(packets[:3]+[b'']))
                for binary, error in [(args.decoder, INVALID_INPUT), (args.reference, 1)]:
                    assert subprocess.run([binary, '--pcm', empty], capture_output=True).returncode == error
                packets = packets[:-4]
            compare(args.decoder, args.reference, root/(name+'.bit'), packets)


def mkv(headers, clusters):
    def length(n):
        return b'\xff'*(n//255)+bytes([n % 255])
    id_header = headers[0]
    private = b'\x02'+length(len(id_header))+length(len(headers[1]))+b''.join(headers)
    audio = integer('9f', id_header[11])+element('b5', struct.pack('>d', struct.unpack_from('<I', id_header, 12)[0]))
    track = integer('d7', 1)+integer('83', 2)+element('86', b'A_VORBIS')+element('63a2', private)+element('e1', audio)
    segment = element('1654ae6b', element('ae', track))
    for tick, group in clusters:
        segment += element('1f43b675', integer('e7', tick)+group)
    return element('1a45dfa3', element('4282', b'matroska'))+element('18538067', segment)


def cursor_tests(args, root):
    rate, channels = 44100, 2
    packets = list(ogg_packets(fixture(args.reference, channels, rate, 'transitions')))
    path = root/'timing.mka'
    raw = root/'audio.bit'

    def decode(mode, target=0):
        return run([args.cursor, '--webm'+mode, target, path])

    for method in (0, 1, 2, 3):
        frames = packets[3:]
        if method == 2:
            frames = [frames[0]]*150
        raw.write_bytes(framed(packets[:3]+frames))
        lengths = [n for n, _ in timings(args.reference, raw)]
        reference = run([args.decoder, '--pcm', raw])
        clusters, expected, timeline = [], bytearray(), []
        sample = 0
        for i in range(0, len(frames), 1 if method == 0 else 4):
            group = frames[i:i+(1 if method == 0 else 4)]
            counts = lengths[i:i+len(group)]
            total = sum(counts)
            stamp = round(sample*1000/rate)
            gap = 4410 if i >= 8 else 0
            lead = min(total, counts[0]+5) if i == 4 else 0
            tail = min(total, counts[-1]+7) if i == 8 else 0
            padding = round((tail-lead)*1e9/rate)
            clusters.append((stamp+round(gap*1000/rate), block(group, method if len(group)>1 else 0, padding)))
            before = 0
            for n in counts:
                first = max(before, lead)
                end = min(before+n, total-tail)
                if end > first:
                    origin = sample+first
                    expected += reference[origin*4*channels:(sample+end)*4*channels]
                    timeline.append((origin+gap, end-first))
                before += n
            sample += total
        path.write_bytes(mkv(packets[:3], clusters))
        actual = decode('')
        assert actual == expected, (method, len(actual), len(expected))
        timing = [tuple(map(int, r.split())) for r in decode('-timing').splitlines()]
        assert [n for _, n in timing] == [n for _, n in timeline]
        assert all(abs(x-y) <= math.ceil(rate/2000) for (x,_), (y,_) in zip(timing, timeline))
        for target in [0, 83, timing[len(timing)//2][0]+1, timing[-1][0]+timing[-1][1]-2, timing[-1][0]+8192]:
            offset = sum(min(n, max(0, target-start)) for start, n in timing)*channels*4
            for mode in ('', '-warm'):
                assert decode(mode,target) == actual[offset:], (method, mode, target)


def playback(args, root):
    cmd = [args.player, '--media-engine', 'native']
    env = {k:v for k,v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    capture = root/'capture.f32'
    pcm_env = dict(env, BULGAWATCH_TEST_PCM=str(capture))
    ogg = root/'track.ogg'
    ogg.write_bytes(fixture(args.reference, 2, 44100, 'transitions'))
    standalone = root/'audio.mka'
    run([args.ffmpeg, '-v', 'error', '-i', ogg, '-c:a', 'copy', standalone])
    run([*cmd, '--audio-only', standalone], env=pcm_env)
    baseline = capture.read_bytes()
    assert abs(len(baseline)//8 - 3*48000) < 480
    assert max(array.array('f',baseline)) > .1
    for video, ext in [('libvpx', 'webm'), ('libvpx-vp9','mkv')]:
        movie = root/f'av.{ext}'
        run([args.ffmpeg,'-v','error','-f','lavfi','-i','testsrc2=size=320x180:rate=15:duration=3',
             '-i',ogg,'-f','lavfi','-i','sine=frequency=699:sample_rate=48000:duration=3',
             '-map','0:v','-map','1:a','-map','2:a','-c:v',video,'-c:a:0','copy','-c:a:1','libopus',
             '-disposition:a:0','default','-disposition:a:1','0',movie])
        listing = run([*cmd,'--list-tracks',movie]).decode()
        assert 'codec=vorbis' in listing and listing.count('selectable with --aid') == 2
        run([*cmd,'--audio-only','--aid','1',movie],env=pcm_env)
        selected = capture.read_bytes()
        assert selected == baseline
        run([*cmd,'--stats',movie],env=dict(pcm_env,BULGAWATCH_TEST_DIAGNOSTICS='basic',BULGAWATCH_TEST_NO_SUBTITLES='1'))
        assert capture.read_bytes() == selected
        run([*cmd,'--audio-only','--aid','2',movie],env=pcm_env)
        assert capture.read_bytes() != selected
        result = subprocess.run([*cmd,'--aid','1','--stats',movie],env=dict(env,BULGAWATCH_TEST_AUDIO_TRACKS='paused'),
                                capture_output=True,timeout=30,check=True)
        final = [line for line in result.stderr.decode().splitlines() if line.startswith('[stats] kind=final ')]
        stats = dict(item.split('=',1) for line in final for item in line.split() if '=' in item)
        assert (stats['track_revision'],stats['track_error'],stats['video_generation']) == ('3','0','0'), final
        bad = root/f'bad.{ext}'
        contents = movie.read_bytes()
        assert b'\x05vorbis' in contents
        bad.write_bytes(contents.replace(b'\x05vorbis', b'\x06vorbis', 1))
        listing = run([*cmd,'--list-tracks',bad]).decode()
        assert listing.count('selectable with --aid') == 1, listing
        run([*cmd,'--audio-only',bad],env=pcm_env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('reference','decoder','cursor','player','ffmpeg','vectors'):
        parser.add_argument('--'+name,type=Path,required=name=='reference')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        if args.decoder:
            codec_tests(args,root)
        if args.cursor:
            cursor_tests(args,root)
        if args.player:
            playback(args,root)


if __name__ == '__main__':
    main()
