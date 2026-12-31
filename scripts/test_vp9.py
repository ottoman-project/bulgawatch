"""Byte-exact VP9 decoder and WebM seek, visibility and malformed-input checks."""
import argparse
import hashlib
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from probe_status import INVALID_INPUT
from test_vp8 import element, run, unpack_ivf, webm


def superframe(parts):
    width = max(1, (max(map(len, parts)).bit_length()+7)//8)
    marker = bytes([0xc0 | (width-1) << 3 | (len(parts)-1)])
    return b''.join(parts) + marker + b''.join(len(p).to_bytes(width, 'little') for p in parts) + marker


def tests(root, args):
    clip, film = root/'clip.ivf', root/'clip.webm'
    def encode(profile, fmt, size, n, *options):
        run(args.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', f'testsrc=size={size}:rate=25',
            '-pix_fmt', fmt, '-frames:v', str(n), '-c:v', 'libvpx-vp9', '-threads', '2',
            '-profile:v', str(profile), '-g', '12', *options, clip)

    def compare(flag, path, oracle):
        actual = run(args.decoder, *flag, path)
        assert actual == oracle, (path, flag, len(actual), len(oracle),
                                  next((i for i, (a, b) in enumerate(zip(actual, oracle)) if a != b), None))

    for profile, formats in enumerate((('yuv420p',), ('yuv444p', 'yuv422p', 'yuv440p', 'gbrp'),
                                       ('yuv420p10le', 'yuv420p12le'),
                                       ('yuv444p12le', 'yuv422p10le', 'yuv440p12le', 'gbrp10le'))):
        for fmt in formats:
            rgb = ('-colorspace', 'rgb', '-color_range', 'pc') if fmt.startswith('gbr') else ()
            encode(profile, fmt, '163x91', 24, *rgb)
            expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip,
                           '-fps_mode', 'passthrough', '-pix_fmt', fmt, '-f', 'rawvideo', '-')
            compare(['--retry'], clip, expected)
            run(args.ffmpeg, '-v', 'error', '-y', '-i', clip, '-c', 'copy', film)
            compare([], film, expected)
            rows = [list(map(int, s.split())) for s in run(args.decoder, '--timestamps', film).splitlines()]
            assert rows == [[i*40000000, 40000000, 163, 91] for i in range(24)], (fmt, rows)
            for option in ('--seek-ms', '--warm-seek-ms'):
                compare([option, '490'], film, expected[len(expected)//24*13:])
            if args.player:
                assert int(run(args.player, '--media-engine', 'native', '--probe', film)) == 24

    for profile, fmt in ((0, 'yuv420p'), (3, 'yuv444p12le')):
        encode(profile, fmt, '1024x257', 6, '-tile-columns', '2', '-tile-rows', '2',
               '-frame-parallel', '0', '-lossless', '1', '-g', '3')
        expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
        for flags in ([], ['--serial'], ['--retry']):
            compare(flags, clip, expected)

    for profile, fmt, columns in ((0, 'yuv420p', 0), (3, 'yuv444p12le', 1),
                                  (0, 'yuv420p', 2), (1, 'yuv422p', 2),
                                  (3, 'yuv440p10le', 2), (3, 'yuv444p12le', 2)):
        encode(profile, fmt, '1153x319', 6, '-tile-columns', str(columns), '-tile-rows', '1',
               '-frame-parallel', '0', '-crf', '32', '-g', '3')
        expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
        for flags in ([], ['--serial'], ['--retry'], ['--retry-serial']):
            compare(flags, clip, expected)

    encode(0, 'yuv420p', '2113x257', 6, '-tile-columns', '3', '-tile-rows', '1',
           '-frame-parallel', '0', '-crf', '32', '-g', '3')
    expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
    for flags in ([], ['--serial'], ['--retry']):
        compare(flags, clip, expected)

    run(args.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i',
        'color=c=gray:size=384x192:rate=25[bg];testsrc2=size=64x64:rate=25[patch];'
        '[bg][patch]overlay=x=8*n:y=56', '-frames:v', '40', '-c:v', 'libvpx-vp9',
        '-threads', '2', '-g', '40', '-lag-in-frames', '0', '-crf', '32', clip)
    expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
    for flags in ([], ['--serial'], ['--retry']):
        compare(flags, clip, expected)

    encode(0, 'yuv420p', '160x96', 10, '-error-resilient', '1')
    resilient = clip.read_bytes()
    expected = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
    # Past-independence setup clears the reference sign biases after reading
    # the three reference indices. Changing the sign flags has no pixel effect.
    changed = bytearray(resilient[:32])
    for pts, payload in unpack_ivf(resilient):
        b = bytearray(payload)
        if b[0] == 0x87:
            b[2] ^= 0x11
            b[3] ^= 0x10
        changed += struct.pack('<IQ', len(b), pts) + b
    clip.write_bytes(changed)
    compare([], clip, expected)

    encode(0, 'yuv420p', '96x64', 1)
    original = clip.read_bytes()
    key = unpack_ivf(original)[0][1]
    raw = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
    hidden_key = bytes([key[0] & ~2]) + key[1:]
    hidden_then_show = superframe([hidden_key, b'\x88'])
    clip.write_bytes(original[:32] + struct.pack('<IQ', len(hidden_then_show), 0) + hidden_then_show)
    compare([], clip, raw)
    encode(2, 'yuv420p10le', '129x71', 2)
    resized = run(args.ffmpeg, '-v', 'error', '-c:v', 'libvpx-vp9', '-i', clip, '-f', 'rawvideo', '-')
    clip.write_bytes(original + clip.read_bytes()[32:])
    compare([], clip, raw+resized)

    packet = superframe([key, b'\x88'])
    group = element(0xa0, element(0xa1, b'\x81\0\0\x80'+packet) + element(0x9b, 80))
    for cues in (True, False):
        film.write_bytes(webm([(0, [group])], cues=cues, unknown=not cues, codec=b'V_VP9'))
        compare([], film, raw*2)
        compare(['--seek-ms', '40'], film, raw)
        assert run(args.decoder, '--timestamps', film).splitlines() == [b'0 40000000 96 64', b'40000000 40000000 96 64']
    redisplay_then_key = superframe([b'\x88', key])
    later = element(0xa0, element(0xa1, b'\x81\0\0\x80'+redisplay_then_key) + element(0x9b, 80))
    film.write_bytes(webm([(0, [group]), (80, [later])], codec=b'V_VP9'))
    for option in ('--seek-ms', '--warm-seek-ms'):
        compare([option, '100'], film, raw)
    for body in (b'\x88', b'\x00', key[:len(key)//2], b'\xc1\x00\x01\xc1', b'\xc1\xff\xff\xc1'):
        clip.write_bytes(original[:32] + struct.pack('<IQ', len(body), 0) + body)
        assert subprocess.run([args.decoder, clip], stdout=subprocess.DEVNULL, timeout=15).returncode == INVALID_INPUT


def corpus(args):
    for row in Path(__file__).with_name('vp9-vectors.sha1').read_text().splitlines():
        checksum, name = row.split()
        path = Path(args.vectors)/name
        assert hashlib.sha1(path.read_bytes()).hexdigest() == checksum, name
        def digest(command):
            with subprocess.Popen(command, stdout=subprocess.PIPE) as child:
                value = hashlib.file_digest(child.stdout, 'sha256').digest()
                assert child.wait() == 0, command
                return value
        expected = digest([args.vpxdec, '--rawvideo', '-o', '-', path])
        modes = [[], ['--serial']]
        if 'intra-only' in name:
            modes.extend([['--seek-ms', '0'], ['--warm-seek-ms', '0']])
        for mode in modes:
            assert digest([args.decoder, *mode, path]) == expected, (name, mode)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--decoder', required=True)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player')
    parser.add_argument('--vectors', default=os.getenv('BULGAWATCH_VP9_VECTORS'))
    parser.add_argument('--vpxdec', default=os.getenv('BULGAWATCH_VPXDEC', 'vpxdec'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        tests(Path(tmp), args)
    if args.vectors:
        corpus(args)
    print('VP9 differential checks passed')


if __name__ == '__main__':
    main()
