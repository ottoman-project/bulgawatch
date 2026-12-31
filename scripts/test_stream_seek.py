"""After a seek with FFmpeg's decoder no picture is missing or wrong, and the sound starts in time.
Transport and program streams have no list of key pictures; the other files are for comparison."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import tempfile

VIDEO = ['-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=25']
# After a seek FFmpeg can take a part of a regular tone in MP2 for the start of a packet, again and again.
SOUND = ['-f', 'lavfi', '-i', 'anoisesrc=amplitude=0.3:seed=7:sample_rate=48000']
AVC = ['-c:v', 'libx264', '-bf', '3', '-g', '30']
AAC = ['-c:a', 'aac']


def x264(options):
    return ['-c:v', 'libx264', '-x264-params', 'scenecut=0:'+options]


def x265(options):
    return ['-c:v', 'libx265', '-x265-params', 'log-level=none:keyint=30:bframes=4:'+options]


CLIPS = {
    'plain.ts': [*VIDEO, *AVC],
    'sound.ts': [*VIDEO, *SOUND, *AVC, *AAC],
    'long.ts': [*VIDEO, *SOUND, '-c:v', 'libx264', '-bf', '3', '-g', '250', *AAC],
    'open.ts': [*VIDEO, *SOUND, *x264('keyint=20:open-gop=1:bframes=3'), *AAC],
    'refresh.ts': [*VIDEO, *x264('keyint=20:intra-refresh=1:bframes=0')],
    'refresh.mp4': [*VIDEO, *x264('keyint=20:intra-refresh=1:bframes=0')],
    'disc.m2ts': [*VIDEO, *SOUND, *AVC, '-c:a', 'ac3'],
    'hevc.ts': [*VIDEO, *SOUND, *x265('open-gop=0'), *AAC],
    'hevc-open.ts': [*VIDEO, *SOUND, *x265('open-gop=1'), *AAC],
    'mpeg2.ts': [*VIDEO, *SOUND, '-c:v', 'mpeg2video', '-bf', '2', '-g', '15', '-b:v', '2M', '-c:a', 'mp2'],
    'mpeg2.mpg': [*VIDEO, *SOUND, '-c:v', 'mpeg2video', '-bf', '2', '-g', '15', '-b:v', '2M', '-c:a', 'mp2'],
    'wrap.ts': [*VIDEO, *SOUND, *AVC, *AAC, '-output_ts_offset', '95440'],
    'late-sound.ts': [*VIDEO, '-itsoffset', '1.5', *SOUND, *AVC, *AAC],
    'late-pictures.ts': ['-itsoffset', '1.5', *VIDEO, *SOUND, *AVC, *AAC],
    'short-sound.ts': [*VIDEO, '-t', '1.5', *SOUND, *AVC, *AAC],
    'short-sound.mkv': [*VIDEO, '-t', '1.5', *SOUND, *AVC, *AAC],
    'short-pictures.ts': ['-t', '1.5', *VIDEO, *SOUND, *AVC, *AAC],
    'only-sound.ts': [*SOUND, *AAC],
    'sound.mp4': [*VIDEO, *SOUND, *AVC, *AAC],
    'sound.mkv': [*VIDEO, *SOUND, *AVC, *AAC],
    'sound.flv': [*VIDEO, *SOUND, *AVC, *AAC, '-ar', '44100'],
    'plain.avi': [*VIDEO, '-c:v', 'libx264', '-bf', '0', '-g', '30'],
}
TIMES = (4.9, 0.001, 3.1, 1.2, 1.16, 1.24, 0.04, 5.6, 2.4, 2.41, 2.36, 0.3, 4.0, 1.0, 2.0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--seeker', required=True)
    args = parser.parse_args()

    def check(root, name):
        path = root/name
        if name == 'recording.ts':
            subprocess.run([args.ffmpeg, '-nostdin', '-y', '-v', 'error', *CLIPS['sound.ts'][:8], *AVC, *AAC, '-t', '6', '-pix_fmt', 'yuv420p', root/'whole.ts'],
                           check=True, timeout=60)
            data = (root/'whole.ts').read_bytes()
            path.write_bytes(data[len(data)//9:])
        else:
            subprocess.run([args.ffmpeg, '-nostdin', '-y', '-v', 'error', *CLIPS[name], '-t', '6', *(() if name == 'only-sound.ts' else ('-pix_fmt', 'yuv420p')), path],
                           check=True, timeout=60)
        r = subprocess.run([args.seeker, path, *map(str, TIMES)], capture_output=True, text=True, errors='replace', timeout=120)
        return name, r.returncode, r.stdout.strip().replace('\n', ', '), r.stderr.strip()

    failed = 0
    with tempfile.TemporaryDirectory(prefix='bulgawatch-seek-') as directory, ThreadPoolExecutor(3) as pool:
        for name, code, what, errors in pool.map(lambda name: check(Path(directory), name), [*CLIPS, 'recording.ts']):
            print('PASS' if code == 0 else 'FAIL', name+':', what)
            if code != 0:
                failed += 1
                print(errors[-1500:])
    raise SystemExit(1 if failed else 0)


if __name__ == '__main__':
    main()
