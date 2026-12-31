"""Damage in a file costs what is near it with FFmpeg's decoder. Pictures are whole again at the next
key picture, and sound keeps its time. A file in which nothing can be decoded still gives an error."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import random
import subprocess
import tempfile

VIDEO = ['-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=25']
SOUND = ['-f', 'lavfi', '-i', 'anoisesrc=amplitude=0.3:seed=7:sample_rate=48000,aformat=channel_layouts=stereo']
AVC = ['-c:v', 'libx264', '-bf', '3', '-g', '30']
MPEG2 = ['-c:v', 'mpeg2video', '-g', '15', '-bf', '2', '-b:v', '2M']
CLIPS = {
    'avc-aac.mp4': [*AVC, '-c:a', 'aac'],
    'avc-aac.ts': [*AVC, '-c:a', 'aac'],
    'avc-ac3.ts': [*AVC, '-c:a', 'ac3'],
    'hevc-aac.ts': ['-c:v', 'libx265', '-x265-params', 'log-level=none:keyint=30:open-gop=0:bframes=4', '-c:a', 'aac'],
    'mpeg2-mp2.mpg': [*MPEG2, '-c:a', 'mp2'],
    'mpeg2-mp2.ts': [*MPEG2, '-c:a', 'mp2'],
    'mpeg4-mp3.avi': ['-c:v', 'mpeg4', '-g', '30', '-c:a', 'libmp3lame'],
    'mjpeg-pcm.avi': ['-c:v', 'mjpeg', '-c:a', 'pcm_s16le'],
    'vp9-opus.webm': ['-c:v', 'libvpx-vp9', '-deadline', 'realtime', '-cpu-used', '8', '-g', '30', '-c:a', 'libopus'],
    'alac.mp4': ['-c:a', 'alac'],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('ffmpeg', 'ffprobe', 'seeker'):
        parser.add_argument('--'+name, required=True)
    args = parser.parse_args()

    def decode(path):
        r = subprocess.run([args.seeker, path], capture_output=True, text=True, errors='replace', timeout=60)
        rows = [line.split() for line in r.stdout.splitlines()]
        found = {kind: [(round(float(row[1]), 3), row[2]) for row in rows if row[0] == kind and row[1] not in ('end', 'error')] for kind in ('video', 'sound')}
        return found['video'], found['sound'], [row for row in rows if row[1] in ('end', 'error')]

    def check(root, name):
        path, bad = root/name, root/f'damaged-{name}'
        pictures = name != 'alac.mp4'
        subprocess.run([args.ffmpeg, '-nostdin', '-y', '-v', 'error', *(VIDEO if pictures else []), *SOUND, *CLIPS[name], '-t', '5',
                        *(['-pix_fmt', 'yuvj420p' if 'mjpeg' in name else 'yuv420p'] if pictures else []), path], check=True, timeout=60)
        data = path.read_bytes()
        info = json.loads(subprocess.run([args.ffprobe, '-v', 'error', '-show_entries', 'packet=codec_type,pts_time,dts_time,pos,size,flags:format=start_time', '-of', 'json', path],
                                         check=True, capture_output=True, timeout=60).stdout)
        origin = float(info['format'].get('start_time', 0))
        whole = decode(path)
        assert [row[1] for row in whole[2]] == ['end']*(1+pictures), (name, whole[2])
        assert len(whole[0]) == 125*pictures, (name, len(whole[0]))
        noise = random.Random(name)
        for kind in ('video', 'audio') if pictures else ('audio',):
            rows = [p for p in info['packets'] if p['codec_type'] == kind]
            times = [float(p.get('pts_time', p.get('dts_time', 0)))-origin for p in rows]
            keys = sorted(t for t, p in zip(times, rows) if 'K' in p['flags'])
            for part in (.2, .45, .7):
                i = next(i for i in range(int(len(rows)*part), len(rows)) if 'pos' in rows[i] and int(rows[i]['size']) > 60)
                at, size = int(rows[i]['pos']), min(int(rows[i]['size']), 1500)
                at, size = at+30, size-30
                for fill in b'\xff'*size, bytes(size), noise.randbytes(size):
                    bad.write_bytes(data[:at]+fill+data[at+size:])
                    left = decode(bad)
                    label = (name, kind, part, fill[:4])
                    assert [row[1] for row in left[2]] == ['end']*(1+pictures), (*label, left[2])
                    if kind == 'video':
                        first = max([t for t in keys if t <= times[i]+.001], default=0)-.2
                        last = min([t for t in keys if t > times[i]+.05], default=99)
                        kept = [p for p in whole[0] if p[0] < first or p[0] >= last-.001]
                        assert kept == [p for p in left[0] if p[0] < first or p[0] >= last-.001], (*label, first, last)
                    else:
                        assert left[0] == whole[0], label
                        kept, lost = {t for t, _ in left[1]}, [t for t, _ in whole[1] if t not in {t for t, _ in left[1]}]
                        near = [t for t in lost if not {round(t+d, 3) for d in (-.001, .001)} & kept]
                        assert all(abs(t-times[i]) < .4 for t in near), (*label, times[i], near)
                        assert left[1][-1][0] >= whole[1][-1][0]-.001, (*label, left[1][-1])
        if name == 'avc-aac.mp4':
            changed = bytearray(data)
            for p in info['packets']:
                at, size = int(p['pos']), int(p['size'])
                changed[at:at+size] = b'\xff'*size
            bad.write_bytes(changed)
            left = decode(bad)
            assert not left[0] and not left[1] and [row[1] for row in left[2]] == ['error', 'error'], (name, left[2])
        return name

    with tempfile.TemporaryDirectory(prefix='bulgawatch-damage-') as directory, ThreadPoolExecutor(4) as pool:
        for name in pool.map(lambda name: check(Path(directory), name), CLIPS):
            print('PASS', name)


if __name__ == '__main__':
    main()
