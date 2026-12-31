"""H.266 checks: conformance hashes, vvenc clips and damaged input."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile

from probe_status import INVALID_INPUT, OUT_OF_MEMORY, UNSUPPORTED

SOURCE = 'mandelbrot=s={size}:r=25:end_scale=0.05:end_pts=60,rotate=0.02*n,noise=alls=6:allf=t'
CLIPS = (
    ('fast', '416x240', 1, 'faster', 30, 1, 3, ''),
    ('slow', '416x240', 1, 'slow', 24, 1, 3, 'LMCSEnable=1'),
    ('eight', '416x240', 0, 'medium', 32, 1, 3, ''),
    ('plain', '416x240', 1, 'slow', 27, 1, 3, 'LoopFilterDisable=1 EncDbOpt=0 SAO=0 ALF=0 CCALF=0'),
    ('deblock', '416x240', 1, 'medium', 40, 1, 3, 'SAO=0 ALF=0 CCALF=0'),
    ('offset', '416x240', 1, 'medium', 37, 1, 3, 'SAO=1 ALF=0 CCALF=0'),
    ('partial', '264x136', 1, 'medium', 22, 1, 3, ''),
    ('inter', '416x240', 1, 'medium', 30, 32, 33, ''),
    ('tools', '264x136', 1, 'slow', 26, 16, 25, 'LMCSEnable=1'),
    ('inter8', '416x240', 0, 'fast', 34, 32, 33, ''),
    ('unfiltered', '264x136', 1, 'medium', 28, 16, 17, 'LoopFilterDisable=1 EncDbOpt=0 SAO=0 ALF=0 CCALF=0'),
)
MOVIES = (
    ('movie', '832x480', 1, 'faster', 32, 32, 65, ''),
    ('movie8', '416x240', 0, 'fast', 34, 16, 33, ''),
    ('wide', '1920x1080', 1, 'faster', 34, 16, 25, ''),
)
CLEAN = (0, OUT_OF_MEMORY, INVALID_INPUT, UNSUPPORTED)
MODES = ((2, 2), (4, 4), (6, 4), (4, 1))


def run(*command, **options):
    return subprocess.run([str(c) for c in command], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, **options)


def stream(folder):
    return next((p for p in sorted(folder.rglob('*')) if p.suffix.lower() in ('.bit', '.266', '.vvc', '.bin')), None)


def conformance(args, path):
    result = run(args.decoder, '--verify-hash', path)
    if result.returncode == UNSUPPORTED:
        return 0, 0
    counts = re.search(rb'good (\d+) bad (\d+) other (\d+)', result.stdout)
    assert result.returncode == 0 and counts, (path, result.returncode, result.stdout[-200:])
    good, bad, other = map(int, counts.groups())
    assert bad == 0, (path, result.stdout[-300:])
    return good, other


def digest(args, path, threads, window):
    with subprocess.Popen([args.decoder, '--threads', str(threads), '--window', str(window), str(path)], stdout=subprocess.PIPE) as child:
        total = hashlib.md5()
        while block := child.stdout.read(1 << 20):
            total.update(block)
        return total.digest(), child.wait(300)


def threaded(args, path):
    wanted = digest(args, path, 1, 1)
    for mode in MODES:
        assert digest(args, path, *mode) == wanted, (path, mode)


def encode(root, args, name, size, deep, preset, qp, period, frames, options):
    raw, clip = root/f'{name}.yuv', root/f'{name}.266'
    made = run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', SOURCE.format(size=size), '-frames:v', frames,
               '-pix_fmt', 'yuv420p10le' if deep else 'yuv420p', '-f', 'rawvideo', raw)
    assert made.returncode == 0, made.stderr
    depth = ('-c', 'yuv420_10') if deep else ('-c', 'yuv420', '--internal-bitdepth', 8)
    made = run(args.vvenc, '-i', raw, '-s', size, *depth, '-r', 25, '-ip', period, '-q', qp, '--preset', preset, '-t', 2,
               '--additional', f'SEIDecodedPictureHash=1 {options}', '-o', clip)
    assert made.returncode == 0, (name, made.stdout[-300:], made.stderr[-300:])
    return clip


def clip_case(root, args, case):
    clip = encode(root, args, *case)
    out = root/f'{case[0]}.ref'
    assert run(args.vvdec, '-b', clip, '-o', out, '-t', 2, '-v', 0).returncode == 0, clip
    result = run(args.decoder, clip)
    assert result.returncode == 0 and result.stdout == out.read_bytes(), (case, result.returncode, len(result.stdout))
    threaded(args, clip)
    # vvenc writes wrong hashes for some 8-bit inter pictures. vvdec and FFmpeg
    # report them too, so only the comparison above counts there.
    if case[2] or case[5] == 1:
        assert conformance(args, clip) == (case[6], 0), case


def movie_case(root, args, case):
    name, size, deep, frames = case[0], case[1], case[2], case[6]
    large = int(size.split('x')[0]) > 800
    if args.quick and large:
        frames = min(frames, 17)
        case = (*case[:6], frames, *case[7:])
    clip, reference = encode(root, args, *case), root/f'{case[0]}.ref'
    assert run(args.vvdec, '-b', clip, '-o', reference, '-t', 2, '-v', 0).returncode == 0, clip
    wanted = reference.read_bytes()
    width, height = map(int, size.split('x'))
    picture = width*height*3//2*(2 if deep else 1)
    movies = [root/f'{name}.{suffix}' for suffix in ('mp4', 'mkv', 'ts')]
    for path, kind in zip(movies, ('mp4', 'matroska', 'mpegts')):
        assert run(args.remux, kind, clip, path).returncode == 0, path
        result = run(args.pictures, path)
        assert result.returncode == 0 and result.stdout == wanted, (path.name, result.returncode, len(result.stdout))
        assert run(args.window, path).stdout.rstrip().endswith(b'errors 0'), path.name
        if args.player:
            assert int(run(args.player, '--media-engine', 'native', '--probe', path).stdout) == frames, path.name
    if args.quick and large:
        return
    listed = run(args.ffprobe, '-v', 'error', '-select_streams', 'v', '-show_entries', 'packet=pts,pos,size', '-of', 'csv=p=0', movies[0])
    rows = [tuple(map(int, line.strip(b',').split(b','))) for line in listed.stdout.split()]
    ticks = sorted(row[0] for row in rows)
    for i in range(0, frames, max(1, frames//(5 if width > 1000 else 11))):
        for mode in ('--seek-tick', '--mid-seek-tick', '--group-seek-tick', '--warm-seek-tick'):
            result = run(args.pictures, mode, ticks[i], movies[0])
            assert result.returncode == 0 and wanted.endswith(result.stdout) and len(result.stdout) >= (frames-i)*picture, (name, mode, i, result.returncode)
    data, errors = movies[0].read_bytes(), 0
    for seed in range(args.damage//6):
        chance, changed = random.Random(seed), bytearray(data)
        for _ in range(1+seed % 3):
            _, length, start = chance.choice(rows)
            changed[start+chance.randrange(length if seed % 5 else min(length, 24))] ^= 1 << chance.randrange(8)
        bad = root/f'bad-{name}-{seed}.mp4'
        bad.write_bytes(changed)
        result = run(args.window, bad)
        bad.unlink()
        assert result.returncode == 0, (name, seed, result.returncode, result.stdout[-200:])
        errors += not result.stdout.rstrip().endswith(b'errors 0')
    assert errors, 'no damaged sample was rejected'


def damaged(root, args, kind, period, frames):
    clip = encode(root, args, f'valid-{kind}', '176x144', 1, 'medium', 30, period, frames, '')
    data = clip.read_bytes()

    def status(item):
        name, content = item
        bad = root/f'bad-{kind}-{name}.266'
        bad.write_bytes(content)
        code = run(args.decoder, bad).returncode
        other = run(args.decoder, '--threads', 4, bad).returncode
        bad.unlink()
        assert code in CLEAN and other in CLEAN and (code == 0) == (other == 0), (name, code, other)
        return code
    cases = [(f'cut{i}', data[:len(data)*i//24]) for i in range(1, 24)]
    for seed in range(args.damage):
        state = int.from_bytes(hashlib.sha256(str(seed).encode()).digest(), 'big')
        changed = bytearray(data)
        for _ in range(1+seed % 4):
            changed[state % len(data)] ^= 1 << (state >> 40) % 8
            state //= 1 << 45
        cases.append((f'flip{seed}', bytes(changed)))
    codes = [status(c) for c in cases]
    assert any(codes), 'no damaged stream was rejected'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--decoder', required=True)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--vvenc')
    parser.add_argument('--vvdec')
    parser.add_argument('--ffprobe')
    parser.add_argument('--pictures', help='native_video_yuv')
    parser.add_argument('--player', help='bulgawatch, to check that the player can decode the containers')
    parser.add_argument('--window', help='vvc_window')
    parser.add_argument('--remux')
    parser.add_argument('--quick', action='store_true', help='for slow builds: shorten the larger movies and skip their seeks and damage')
    parser.add_argument('--damage', type=int, default=120)
    parser.add_argument('--threaded-size', type=int, default=300000, help='largest vector to decode with several threads')
    parser.add_argument('--vectors', default=os.getenv('BULGAWATCH_VVC_VECTORS'))
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(6) as pool:
        root = Path(tmp)
        jobs = []
        if args.vvenc and args.vvdec:
            jobs = [pool.submit(clip_case, root, args, case) for case in CLIPS]+[
                pool.submit(damaged, root, args, *kind) for kind in (('intra', 1, 3), ('inter', 16, 17))]
            if args.pictures and args.window and args.remux and args.ffprobe:
                jobs += [pool.submit(movie_case, root, args, case) for case in MOVIES]
            else:
                print('native_video_yuv, vvc_window, remux or ffprobe missing: skipped containers')
        else:
            print('vvenc or vvdec not found: skipped encoded clips')
        paths = []
        if args.vectors:
            paths = [p for p in map(stream, sorted(Path(args.vectors).iterdir())) if p]
            paths.sort(key=lambda p: -p.stat().st_size)
        vectors = [pool.submit(conformance, args, p) for p in paths]
        jobs += [pool.submit(threaded, args, p) for p in paths if p.stat().st_size <= args.threaded_size]
        for job in jobs:
            job.result()
        counts = [job.result() for job in vectors]
        if counts:
            print(f'{len(counts)} streams, {sum(c[0] for c in counts)} pictures match, {sum(c[1] for c in counts)} skipped')


if __name__ == '__main__':
    main()
