"""Byte-exact AV1 decoder, container, seek and malformed-input checks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from probe_status import (
    DARWIN_ENOSYS, DARWIN_ENOTSUP, INVALID_INPUT,
    LIMIT_EXCEEDED, LINUX_EOPNOTSUPP, OUT_OF_MEMORY, UNSUPPORTED,
)
from test_vp8 import element, run, unpack_ivf, webm

SOURCE = 'mandelbrot=s={size}:r=25:end_scale=0.05:end_pts=60,rotate=0.02*n,noise=alls=6:allf=t'
SCREEN = 'testsrc2=s={size}:r=25'
AOM = (
    ('tools', SOURCE, '226x130', 0, '--cq-level=20 --cpu-used=1'),
    ('deep', SOURCE, '226x130', 1, '--cq-level=35 --cpu-used=2'),
    ('sframe', SOURCE, '226x130', 0, '--cq-level=60 --cpu-used=3 --sframe-dist=5 --error-resilient=1'),
    ('deltas', SOURCE, '226x130', 0, '--cq-level=30 --cpu-used=4 --deltaq-mode=2 --delta-lf-mode=1'),
    ('matrix', SOURCE, '226x130', 0, '--cq-level=30 --cpu-used=3 --enable-qm=1 --reduced-tx-type-set=1'),
    ('scaled', SOURCE, '226x130', 0, '--cq-level=40 --cpu-used=3 --resize-mode=3 --superres-mode=2'),
    ('superres', SOURCE, '354x290', 1, '--cq-level=35 --cpu-used=4 --superres-mode=1 --superres-denominator=13'),
    # Super-resolution never codes fewer than 16 columns.
    ('narrow', SOURCE, '26x34', 0, '--cq-level=20 --cpu-used=3 --superres-mode=1 --superres-denominator=16'),
    ('narrowest', SOURCE, '16x34', 1, '--cq-level=20 --cpu-used=3 --superres-mode=1 --superres-denominator=16'),
    ('segments', SOURCE, '226x130', 0, '--cq-level=25 --cpu-used=3 --aq-mode=3 --cdf-update-mode=2 --kf-max-dist=9'),
    ('tiles', SOURCE, '354x290', 0, '--cq-level=40 --cpu-used=4 --tile-columns=2 --tile-rows=1 --sb-size=64'),
    ('screen', SCREEN, '354x290', 0, '--cq-level=30 --cpu-used=3 --tune-content=screen'),
    ('lossless', SCREEN, '226x130', 0, '--lossless=1 --cpu-used=3'),
    ('grain', SOURCE, '226x130', 0, '--cq-level=40 --cpu-used=4 --film-grain-test=3'),
    ('grain10', SOURCE, '226x130', 1, '--cq-level=40 --cpu-used=4 --film-grain-test=7'),
    ('intra', SCREEN, '226x130', 0, '--cq-level=30 --cpu-used=3 --kf-max-dist=0 --tune-content=screen'),
)


def check(args, path, expected, *flags):
    actual = run(args.decoder, *flags, path)
    assert actual == expected, (path, flags, len(actual), len(expected),
                                next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), None))


def oracle(args, path, *flags):
    if args.dav1d:
        with tempfile.NamedTemporaryFile(suffix='.yuv') as out:
            run(args.dav1d, '-q', '--alllayers', '0', '--muxer', 'yuv', *flags, '-i', path, '-o', out.name)
            return Path(out.name).read_bytes()
    return run(args.ffmpeg, '-v', 'error', '-c:v', 'libdav1d', '-i', path, '-fps_mode', 'passthrough', '-f', 'rawvideo', '-')


def aom_case(root, args, case):
    name, source, size, deep, options = case
    raw, clip = root/f'{name}.y4m', root/f'{name}.ivf'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', source.format(size=size), '-frames:v', '12', '-strict', '-1',
        '-pix_fmt', 'yuv420p10le' if deep else 'yuv420p', raw)
    depth = ('--bit-depth=10', '--input-bit-depth=10') if deep else ()
    run(args.aomenc, '-q', '--ivf', '--end-usage=q', *depth, *options.split(), '-o', clip, raw)
    expected = oracle(args, clip)
    for flags in ([], ['--single'], ['--serial'], ['--retry']):
        check(args, clip, expected, *flags)
    if args.dav1d and name not in ('superres', 'scaled', 'narrow', 'narrowest'):
        check(args, clip, oracle(args, clip, '--inloopfilters', 'none', '--filmgrain', '0'), '--no-filters', '--no-grain')


def svt_case(root, args, size, deep, *options):
    clip = root/f'svt-{size}-{deep}.ivf'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', SOURCE.format(size=size), '-frames:v', '12',
        '-pix_fmt', 'yuv420p10le' if deep else 'yuv420p', '-c:v', 'libsvtav1', *options, clip)
    expected = oracle(args, clip)
    for flags in ([], ['--single'], ['--serial'], ['--retry']):
        check(args, clip, expected, *flags)


def containers(root, args):
    clip = root/'media.ivf'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', SOURCE.format(size='162x90'), '-frames:v', '24',
        '-pix_fmt', 'yuv420p10le', '-c:v', 'libsvtav1', '-preset', '10', '-g', '8', '-crf', '40', clip)
    expected = oracle(args, clip)
    frame = len(expected)//24
    for name in ('media.webm', 'media.mkv', 'media.mp4'):
        film = root/name
        run(args.ffmpeg, '-v', 'error', '-i', clip, '-c', 'copy', film)
        check(args, film, expected)
        rows = [line.split() for line in run(args.decoder, '--timestamps', film).splitlines()]
        assert len(rows) == 24 and all(r[2:4] == [b'162', b'90'] for r in rows), rows
        for warm in ([], ['--warm']):
            for tick, index in ((0, 0), (320, 8), (490, 13), (900, 23)):
                check(args, film, expected[index*frame:], *warm, '--seek-ms', str(tick))
        if args.player:
            assert int(run(args.player, '--media-engine', 'native', '--probe', film)) == 24
    # Cues and key flags may point at packets that cannot start decoding.
    packets = unpack_ivf(clip.read_bytes())
    blocks = [(40*i, [element(0xa3, b'\x81\0\0\x80'+data)]) for i, (_, data) in enumerate(packets)]
    film = root/'cues.webm'
    for cues in (True, False):
        film.write_bytes(webm(blocks, cues=cues, codec=b'V_AV1'))
        check(args, film, expected)
        for warm in ([], ['--warm']):
            check(args, film, expected[13*frame:], *warm, '--seek-ms', '490')


PATTERN = 'color=navy:s={size}:r=5,drawgrid=w=37:h=29:t=2:c=yellow,drawgrid=w=64:h=52:t=1:c=white,noise=alls=2:allf=t'


def malformed(root, args, name, source, size, frames, *options):
    clip, bad = root/f'valid-{name}.ivf', root/f'bad-{name}.ivf'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', source.format(size=size), '-frames:v', str(frames),
        '-pix_fmt', 'yuv420p', '-c:v', 'libsvtav1', *options, clip)
    check(args, clip, oracle(args, clip))
    data = clip.read_bytes()
    packets = unpack_ivf(data)
    def write(units):
        bad.write_bytes(data[:32]+b''.join(struct.pack('<IQ', len(u), i)+u for i, u in enumerate(units)))
    def status():
        return subprocess.run([args.decoder, bad], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30).returncode
    key = packets[0][1]
    for unit in (b'\x80', b'\x12', b'\x12\x01', b'\x32\x7f\0', key[:len(key)//2], b'\x0a\x01\xff'):
        write([unit])
        assert status() == INVALID_INPUT, unit
    if '-g' not in options:
        write([p for _, p in packets[1:]])
        assert status() == INVALID_INPUT
    for seed in range(args.damage):
        state = int.from_bytes(hashlib.sha256(str(seed).encode()).digest(), 'big')
        units = [bytearray(p) for _, p in packets]
        for _ in range(1+seed % 4):
            unit = units[state % len(units)]
            state //= 7
            unit[state % len(unit)] ^= 1 << (state >> 20) % 8
            state //= 11
        write(units)
        code = status()
        assert code in (0, OUT_OF_MEMORY, INVALID_INPUT, LIMIT_EXCEEDED,
                        DARWIN_ENOTSUP, DARWIN_ENOSYS, LINUX_EOPNOTSUPP), (seed, code)
        resumed = {hashlib.md5(run(args.decoder, '--resume', *flags, bad)).digest() for flags in ([], ['--single'], ['--serial'])}
        assert len(resumed) == 1, seed


def vector(args, path):
    expected = [line.split() for line in Path(f'{path}.md5').read_text().splitlines() if line.strip()]
    output = run(args.decoder, path)
    at = 0
    deep = 2 if '-b10-' in path.name else 1
    for digest, name in expected:
        w, h = map(int, name.rsplit('-', 2)[1].split('x'))
        size = (w*h+2*((w+1)//2)*((h+1)//2))*deep
        assert hashlib.md5(output[at:at+size]).hexdigest() == digest, name
        at += size
    assert at == len(output), path


def luma(args, path, output):
    header = subprocess.run([args.dav1d, '-q', '--limit', '1', '--muxer', 'yuv4mpeg2', '-i', path, '-o', '-'],
                            capture_output=True).stdout.split(b'\n', 1)[0].decode('ascii', 'replace')
    fields = {f[0]: f[1:] for f in header.split()[1:]}
    if not fields.get('C', '').startswith('mono'):
        return output
    n = int(fields['W'])*int(fields['H'])*(2 if '10' in fields['C'] else 1)
    return b''.join(output[at:at+n] for at in range(0, len(output), n*3//2))


def conformance(root, args, path):
    data = path.read_bytes()
    fuzzed = 'oss-fuzz' in path.parts
    if data[16:24] == bytes(8) and not fuzzed:
        path = root/f'rate-{hashlib.md5(data).hexdigest()}.ivf'
        path.write_bytes(data[:16]+struct.pack('<II', 30, 1)+data[24:])
    results = [subprocess.run([args.decoder, *flags, path], capture_output=True, timeout=100) for flags in ([], ['--serial'])]
    code, output = results[0].returncode, results[0].stdout
    assert (code, output) == (results[1].returncode, results[1].stdout), (path, 'serial output differs')
    if fuzzed:
        assert 0 <= code < 100, (path, code)
    elif code != UNSUPPORTED:
        assert code == 0, (path, code)
        assert luma(args, path, output) == oracle(args, path), path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--decoder', required=True)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player')
    parser.add_argument('--dav1d', default=shutil.which('dav1d'))
    parser.add_argument('--aomenc', default=shutil.which('aomenc'))
    parser.add_argument('--damage', type=int, default=120)
    parser.add_argument('--vectors', default=os.getenv('BULGAWATCH_AV1_VECTORS'))
    parser.add_argument('--dav1d-data', default=os.getenv('BULGAWATCH_AV1_DAV1D_DATA'))
    args = parser.parse_args()
    os.environ['SVT_LOG'] = '1'
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(6) as pool:
        root = Path(tmp)
        jobs = [pool.submit(containers, root, args), pool.submit(malformed, root, args, 'plain', SOURCE, '130x98', 6, '-preset', '10', '-crf', '45'),
                pool.submit(malformed, root, args, 'screen', PATTERN, '640x360', 3, '-preset', '4', '-g', '1', '-crf', '25', '-svtav1-params', 'scm=1'),
                pool.submit(svt_case, root, args, '322x182', 1, '-preset', '4', '-crf', '30'),
                pool.submit(svt_case, root, args, '1282x722', 0, '-preset', '8', '-crf', '40'),
                pool.submit(svt_case, root, args, '1920x1080', 1, '-preset', '9', '-crf', '40', '-svtav1-params', 'film-grain=8')]
        if args.aomenc:
            jobs += [pool.submit(aom_case, root, args, case) for case in AOM]
        else:
            print('aomenc not found: skipped libaom encodes')
        if args.vectors:
            paths = sorted(p for p in Path(args.vectors).iterdir() if p.suffix in ('.ivf', '.mkv'))
            assert paths, args.vectors
            jobs += [pool.submit(vector, args, p) for p in paths]
        if args.dav1d_data:
            assert args.dav1d, 'dav1d is required for its test data'
            # dav1d drops lower spatial layers of units split over packets.
            # Bulga shows them, like libaom.
            paths = sorted(p for p in Path(args.dav1d_data).rglob('*')
                           if p.is_file() and (p.suffix == '.ivf' or 'oss-fuzz' in p.parts and p.name != 'meson.build')
                           and '12-bit' not in p.parts and p.name != 'spatial-layers-corner-cases.ivf')
            assert paths, args.dav1d_data
            jobs += [pool.submit(conformance, root, args, p) for p in paths]
        failures = [e for job in jobs if (e := job.exception())]
        for failure in failures:
            print(type(failure).__name__, str(failure)[:600])
    assert not failures
    print('AV1 differential checks passed')


if __name__ == '__main__':
    main()
