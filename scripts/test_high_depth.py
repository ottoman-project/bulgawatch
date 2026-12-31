#!/usr/bin/env python3
"""Compare every decoded high-depth plane byte and seek output with the FFmpeg CLI."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, timeout=30, **kwargs).stdout


def checksum(data):
    value = 0
    for byte in data:
        value = (value * 31 + byte) % 1000000007
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--binary', action='append', required=True)
    args = parser.parse_args()
    binaries = [str(Path(p).resolve()) for p in args.binary]
    for depth, sub, codec, container in ((10, '420', 'libx264', 'mp4'), (12, '422', 'ffv1', 'matroska'), (16, '444', 'ffv1', 'matroska')):
        with tempfile.TemporaryDirectory(prefix='bulgawatch-high-depth-') as directory:
            clip = Path(directory) / 'clip.media'
            pixel_format = f'yuv{sub}p{depth}le'
            run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=48x32:rate=8:duration=1',
                 '-vf', f"format={pixel_format},geq=lum='lum(X,Y)+mod(X+Y,3)':cb='cb(X,Y)':cr='cr(X,Y)'",
                 '-c:v', codec, '-pix_fmt', pixel_format, '-color_primaries', 'bt709', '-color_trc', 'bt709',
                 '-colorspace', 'bt709', '-f', container, str(clip)])
            pixels = run([args.ffmpeg, '-v', 'error', '-i', str(clip), '-pix_fmt', pixel_format, '-f', 'rawvideo', '-'])
            cw, ch = (48,32) if sub == '444' else (24,32) if sub == '422' else (24,16)
            frame_bytes = (48*32 + 2*cw*ch)*2
            assert len(pixels) == frame_bytes * 8
            expected = f'8\n{(1<<depth)-1}\n{checksum(pixels)}\n4\n{(1<<depth)-1}\n{checksum(pixels[4*frame_bytes:])}\n'.encode()
            for binary in binaries:
                actual = run([binary], cwd=directory)
                assert actual == expected, (pixel_format, binary, actual, expected)
            print(f'PASS {pixel_format}: 8 complete frames and 4 frames after seek at O0/O2')


if __name__ == '__main__':
    main()
