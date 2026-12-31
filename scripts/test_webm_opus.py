#!/usr/bin/env python3
"""Exercise native WebM Opus through the packet cursor and the headless player."""
import argparse
import array
import math
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from probe_status import INVALID_INPUT, UNSUPPORTED


def run(command, **kwargs):
    result = subprocess.run(list(map(str, command)), capture_output=True, timeout=45, **kwargs)
    if result.returncode:
        raise RuntimeError(f'{command}: exit {result.returncode}\n{result.stderr[-2000:].decode(errors="replace")}')
    return result.stdout


def vint(value):
    width = next(w for w in range(1, 9) if value < (1 << (7*w))-1)
    return (1 << (7*width) | value).to_bytes(width, 'big')


def element(tag, payload):
    return bytes.fromhex(tag) + vint(len(payload)) + payload


def integer(tag, value):
    return element(tag, value.to_bytes(max(1, (value.bit_length()+7)//8), 'big'))


def ogg_packets(data):
    pending = bytearray()
    at = 0
    while at < len(data):
        assert data[at:at+4] == b'OggS'
        segments = data[at+26]
        sizes = data[at+27:at+27+segments]
        at += 27+segments
        for n in sizes:
            pending += data[at:at+n]
            at += n
            if n < 255:
                yield bytes(pending)
                pending.clear()
    assert not pending


def block(packets, method=0, padding=0):
    prefix = b''
    if method:
        prefix = bytes([len(packets)-1])
        if method == 1:
            for p in packets[:-1]:
                prefix += b'\xff'*(len(p)//255) + bytes([len(p)%255])
        elif method == 2:
            assert len({len(p) for p in packets}) == 1
        else:
            prefix += vint(len(packets[0]))
            for prev, cur in zip(packets, packets[1:-1]):
                delta = len(cur)-len(prev)
                width = next(w for w in range(1, 9) if abs(delta) < 1 << (7*w-1))
                prefix += ((1 << (7*width)) + (1 << (7*width-1))-1 + delta).to_bytes(width, 'big')
    data = b'\x81\0\0'+bytes([0x80 | method*2])+prefix+b''.join(packets)
    if padding:
        return element('a0', element('a1', data) + element('75a2', padding.to_bytes(8, 'big', signed=True)))
    return element('a3', data)


def webm(head, clusters, gain=0, skip=0, family=0):
    head = head[:10] + struct.pack('<H', skip) + head[12:16] + struct.pack('<hB', gain, family)
    track = (integer('d7', 1)+integer('83', 2)+element('86', b'A_OPUS')+element('63a2', head)
             +integer('56aa', round(skip*1e9/48000))+integer('56bb', 80000000)
             +element('e1', integer('9f', head[9])))
    segment = element('1654ae6b', element('ae', track))
    for milliseconds, payload in clusters:
        segment += element('1f43b675', integer('e7', milliseconds)+payload)
    return element('1a45dfa3', element('4282', b'webm')) + element('18538067', segment)


def packet_length(size):
    if size < 252:
        return bytes([size])
    first = 252+(size%4)
    return bytes([first, (size-first)//4])


def check_framing(decode, head, packets):
    frames = packets[:6]
    toc = frames[0][0]
    assert toc & 3 == 0 and all(p[0] == toc for p in frames)
    payloads = [p[1:] for p in frames]
    def compare_packet(packet, n):
        split = [(i*20, block([p])) for i, p in enumerate(frames[:n])]
        compare(decode(webm(head, [(0, block([packet]))])), decode(webm(head, split)), 0)
    pair = b''.join(payloads[:2])
    compare_packet(bytes([toc|1])+pair, 2)
    compare_packet(bytes([toc|2])+packet_length(len(payloads[0]))+pair, 2)
    compare_packet(bytes([toc|3, 6])+b''.join(payloads), 6)
    vbr = b''.join(packet_length(len(p)) for p in payloads[:-1])
    compare_packet(bytes([toc|3, 0xc6, 255, 2])+vbr+b''.join(payloads)+bytes(256), 6)


def compare(actual, expected, tolerance):
    assert len(actual) == len(expected), (len(actual), len(expected))
    error = max((abs(a-b) for a, b in zip(actual, expected)), default=0)
    assert all(math.isfinite(x) for x in actual) and error <= tolerance, (error, tolerance)


def cursor_tests(ffmpeg, decoder, root):
    file = root/'fixture.webm'
    def decode(data, seek=0, warm=False):
        file.write_bytes(data)
        return array.array('f', run([decoder, '--webm-warm' if warm else '--webm', seek, file]))

    def timing(data, seek=0):
        file.write_bytes(data)
        return [tuple(map(int, row.split())) for row in run([decoder, '--webm-timing', seek, file]).splitlines()]

    for channels in (1, 2):
        signal = '0.2*sin(2*PI*613*t)' + ('|0.15*sin(2*PI*911*t)' if channels == 2 else '')
        packets = {}
        for duration in (10, 20):
            ogg = run([ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', f'aevalsrc={signal}:s=48000:d=0.5',
                       '-c:a', 'libopus', '-b:a', '128k', '-vbr', 'off', '-frame_duration', duration, '-f', 'ogg', '-'])
            head, _, *packets[duration] = ogg_packets(ogg)
        check_framing(decode, head, packets[20])
        for durations, methods in [([20, 20, 20], (1, 2, 3)), ([20, 10, 20], (1, 3))]:
            frames = [packets[d][i] for i, d in enumerate(durations)]
            clusters = [(sum(durations[:i]), block([p])) for i, p in enumerate(frames)]
            expected = decode(webm(head, clusters))
            assert len(expected) == sum(durations)*48*channels
            for method in methods:
                laced = [(0, block(frames, method))]
                compare(decode(webm(head, laced)), expected, 0)
                assert timing(webm(head, laced)) == [(sum(durations[:i])*48, d*48) for i, d in enumerate(durations)]
                assert timing(webm(head, laced, skip=312), 203)[0] == (203, durations[0]*48-312-203)
                assert timing(webm(head, [(150, block(frames, method))]))[0][0] == 7200
                discontinuous = [(0, block([frames[0]])), (90, block([frames[1]]))]
                assert timing(webm(head, discontinuous)) == [(0, durations[0]*48), (4320, durations[1]*48)]
                for ns in (-26000000, 26000000):
                    trimmed = [(0, block(frames, method, ns))]
                    trim = 26*48*channels
                    compare(decode(webm(head, trimmed)), expected[trim:] if ns < 0 else expected[:-trim], 0)
                compare(decode(webm(head, laced, skip=312), 203), expected[(312+203)*channels:], 0)
                compare(decode(webm(head, laced, gain=-768)), [x*10**(-3/20) for x in expected], 1e-6)
        run([ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', f'aevalsrc={signal}:s=48000:d=1.001',
             '-c:a', 'libopus', '-cluster_time_limit', '100', file])
        encoded = file.read_bytes()
        reference = array.array('f', run([ffmpeg, '-v', 'error', '-c:a', 'libopus', '-i', file,
                                         '-f', 'f32le', '-']))
        full = decode(encoded)
        compare(full, reference, 3.2e-5)
        compare(decode(encoded, warm=True), full, 0)
        for seek in (1, 625, 21055, 47960, 50000):
            # Preroll may start with a different filter history. Compare sample
            # alignment and allow its residual after at least 80 ms of warmup.
            actual = decode(encoded, seek)
            compare(decode(encoded, seek, warm=True), actual, 0)
            tail = full[seek*channels:]
            compare(actual, tail, .012)
            if actual:
                rms = math.sqrt(sum((a-b)**2 for a, b in zip(actual, tail))/len(actual))
                assert rms < .002, (seek, rms)
        invalid = [webm(head, clusters, family=1), webm(head, [(0, block([b'\xff\x3f']))]),
                   webm(head, [(0, block(frames, 1, 1000000000))]), encoded[:24]]
        for packet in (b'\x79\0', b'\x7a\xfc', b'\x7b\0', b'\xfb\x41\xff', bytes(1277)):
            invalid.append(webm(head, [(0, block([packet]))]))
        for data in invalid:
            file.write_bytes(data)
            r = subprocess.run([decoder, '--webm', '0', file], capture_output=True, timeout=10)
            assert r.returncode in (INVALID_INPUT, UNSUPPORTED), r.returncode
        print(f'PASS WebM Opus {channels}ch PCM, selection, lacing, gain, trim, seek and invalid input')


def playback(ffmpeg, player, root):
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    videos = ['libvpx', 'libvpx-vp9']
    if b'libsvtav1' in run([ffmpeg, '-hide_banner', '-encoders']):
        videos.append('libsvtav1')
    else:
        print('libsvtav1 not found: skipped AV1 playback')
    for video in videos:
        file = root/(video+'.webm')
        run([ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=15:duration=1',
             '-f', 'lavfi', '-i', 'sine=frequency=610:sample_rate=48000:duration=1',
             '-f', 'lavfi', '-i', 'aevalsrc=0.1*sin(2*PI*411*t)|0.2*sin(2*PI*763*t):s=48000:d=1',
             '-map', '0:v', '-map', '1:a', '-map', '2:a', '-c:v', video, '-c:a', 'libopus',
             '-metadata:s:a:0', 'language=eng', '-metadata:s:a:1', 'title=Stereo',
             '-disposition:a:0', '0', '-disposition:a:1', 'default', file])
        cmd = [player, '--media-engine', 'native']
        listing = run([*cmd, '--list-tracks', file]).decode()
        assert listing.count('selectable with --aid') == 2, listing
        capture = root/'capture.f32'
        audio = []
        for choice in ('auto', '1', '2'):
            run([*cmd, '--audio-only', '--aid', choice, file], env=dict(env, BULGAWATCH_TEST_PCM=str(capture)))
            samples = array.array('f', capture.read_bytes())
            assert len(samples) == 96000 and max(map(abs, samples)) > .05, len(samples)
            audio.append(samples)
        assert audio[0] == audio[2] and audio[0] != audio[1]
        run([*cmd, '--stats', file], env=dict(env, BULGAWATCH_TEST_DIAGNOSTICS='basic', BULGAWATCH_TEST_NO_SUBTITLES='1', BULGAWATCH_TEST_PCM=str(capture)))
        compare(array.array('f', capture.read_bytes()), audio[0], 1e-6)
        result = subprocess.run([*cmd, '--aid', '1', '--stats', file], capture_output=True, timeout=20,
                                env=dict(env, BULGAWATCH_TEST_AUDIO_TRACKS='paused'))
        log = result.stderr.decode()
        assert result.returncode == 0, (result.returncode, log[-1200:])
        final = [line for line in log.splitlines() if line.startswith('[stats] kind=final ')]
        stats = dict(item.split('=', 1) for line in final for item in line.split() if '=' in item)
        assert (stats['track_revision'], stats['track_error'], stats['video_generation']) == ('3', '0', '0'), final
        print(f'PASS {video} with selectable mono and stereo Opus through {player}')

    surround = root/'surround.webm'
    run([ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'anullsrc=r=48000:cl=5.1:d=0.1',
         '-c:a', 'libopus', surround])
    native = run([*cmd, '--list-tracks', surround]).decode()
    assert 'codec=opus' in native and 'selectable with --aid' in native, native
    provider = run([player, '--media-engine', 'provider', '--list-tracks', surround]).decode()
    assert 'selectable with --aid' in provider, provider
    run([*cmd, '--audio-only', '--aid', '0', surround], env=env)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--ffmpeg', required=True)
    p.add_argument('--decoder')
    p.add_argument('--player')
    args = p.parse_args()
    if not (args.decoder or args.player):
        p.error('supply --decoder or --player')
    with tempfile.TemporaryDirectory(prefix='bulga-opus-') as directory:
        root = Path(directory)
        if args.decoder:
            cursor_tests(args.ffmpeg, args.decoder, root)
        if args.player:
            playback(args.ffmpeg, args.player, root)


if __name__ == '__main__':
    main()
