#!/usr/bin/env python3
"""Check worker pixels against FFmpeg and exercise both queue bounds and shutdown."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def run(command, **kwargs):
    result = subprocess.run([str(x) for x in command], capture_output=True, timeout=60, **kwargs)
    assert result.returncode == 0, (command, result.returncode, result.stdout, result.stderr)
    return result.stdout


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
    binaries = [Path(x).resolve() for x in args.binary]
    with tempfile.TemporaryDirectory(prefix='bulgawatch-worker-') as directory:
        root = Path(directory)
        # 36 MiB per frame: the byte cap binds before the eight-frame cap.
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i',
             'color=size=3072x2048:rate=4:duration=2', '-pix_fmt', 'yuv444p16le',
             '-c:v', 'ffv1', '-threads', '2', '-f', 'matroska', root / 'big.media'])
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i',
             'color=size=48x32:rate=1:duration=1', '-pix_fmt', 'bgr0',
             '-c:v', 'ffv1', '-f', 'matroska', root / 'unsupported.media'])
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=48x32:rate=24:duration=1',
             '-c:v', 'ffv1', '-f', 'matroska', root / 'fallback.media'])
        native = root / 'native.mp4'
        encodings = [(f'AVC open-gop={gop}', ['-c:v', 'libx264', '-bf', '3', '-g', '12', '-x264-params',
                      f'scenecut=0:b-adapt=0:slices=2:ref=4:open-gop={gop}'], 'h264_metadata', 'yuv420p') for gop in (0, 1)]
        if b'libx265' in run([args.ffmpeg, '-hide_banner', '-encoders']):
            encodings.append(('HEVC IDR', ['-c:v', 'libx265', '-tag:v', 'hvc1', '-x265-params',
                              'log-level=error:pools=1:frame-threads=1:ctu=32:keyint=1'], 'hevc_metadata', 'yuv420p'))
            encodings.append(('HEVC multi-reference I/P', ['-c:v', 'libx265', '-tag:v', 'hev1', '-x265-params',
                              'log-level=error:pools=1:frame-threads=1:ctu=32:bframes=0:ref=4:open-gop=0:keyint=12:scenecut=0'],
                              'hevc_metadata', 'yuv420p'))
            encodings.append(('HEVC I/P/B', ['-c:v', 'libx265', '-tag:v', 'hvc1', '-x265-params',
                              'log-level=error:pools=1:frame-threads=1:ctu=32:bframes=3:b-adapt=0:ref=3:open-gop=0:keyint=12:scenecut=0'],
                              'hevc_metadata', 'yuv420p'))
            encodings.append(('HEVC open GOP', ['-c:v', 'libx265', '-tag:v', 'hev1', '-x265-params',
                              'log-level=error:pools=1:frame-threads=1:ctu=32:bframes=3:b-adapt=0:ref=3:open-gop=1:keyint=12:scenecut=0'],
                              'hevc_metadata', 'yuv420p'))
            encodings.append(('HEVC independent slices', ['-c:v', 'libx265', '-tag:v', 'hev1', '-x265-params',
                              'log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:slices=4:keyint=12:b-adapt=0:scenecut=0'],
                              'hevc_metadata', 'yuv420p'))
            if b'yuv420p10le' in run([args.ffmpeg, '-hide_banner', '-h', 'encoder=libx265']):
                encodings.append(('HEVC Main 10', ['-c:v', 'libx265', '-tag:v', 'hev1', '-x265-params',
                                  'log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:bframes=3:b-adapt=0:open-gop=1:keyint=12:scenecut=0'],
                                  'hevc_metadata', 'yuv420p10le'))
        if b'libsvtav1' in run([args.ffmpeg, '-hide_banner', '-encoders']):
            for fmt in ('yuv420p', 'yuv420p10le'):
                color = ['-vf', 'setparams=color_primaries=bt2020:color_trc=smpte2084:colorspace=bt2020nc'] if fmt == 'yuv420p10le' else []
                for container in ('mp4', 'matroska'):
                    run([args.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', 'testsrc2=size=48x32:rate=24:duration=1',
                         '-pix_fmt', fmt, '-c:v', 'libsvtav1', '-preset', '8', '-crf', '40', '-g', '12',
                         *color, '-f', container, native])
                    pixels = run([args.ffmpeg, '-v', 'error', '-i', native, '-pix_fmt', fmt, '-f', 'rawvideo', '-'])
                    assert len(pixels) == 24*48*32*3//2*(2 if fmt == 'yuv420p10le' else 1)
                    complete = f'frames=24 hash={checksum(pixels)}'
                    expected = [complete, f'frames=11 hash={checksum(pixels[len(pixels)//24*13:])}', complete]
                    for binary in binaries:
                        actual = run([binary, '--native-main10' if fmt == 'yuv420p10le' else '--native'], cwd=root).decode().splitlines()
                        assert actual == expected, (binary, container, fmt, actual, expected)
                        print('PASS', binary.name, 'AV1', container, fmt, 'native seek, rewind and pixel ownership')
        else:
            print('libsvtav1 not found: skipped AV1 worker checks')
        for label, options, metadata, fmt in encodings:
            w, h, x, y = (64, 48, 6, 4)
            if label == 'HEVC independent slices':
                w, h, x, y = 384, 256, 54, 116
            elif label == 'HEVC Main 10':
                w, h, x, y = 512, 288, 166, 118
            fields = f'crop_left={x}:crop_right={w-x-48}:crop_top={y}:crop_bottom={h-y-32}'
            if fmt == 'yuv420p10le':
                fields += ':colour_primaries=9:transfer_characteristics=16:matrix_coefficients=9'
            run([args.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', f'testsrc2=size={w}x{h}:rate=24:duration=1',
                 '-pix_fmt', fmt, *options, '-bsf:v', metadata+'='+fields, native])
            pixels = run([args.ffmpeg, '-v', 'error', '-apply_cropping', '0', '-i', native,
                          '-vf', f'crop=48:32:{x}:{y}', '-pix_fmt', fmt, '-f', 'rawvideo', '-'])
            complete = f'frames=24 hash={checksum(pixels)}'
            expected = [complete, f'frames=11 hash={checksum(pixels[len(pixels)//24*13:])}', complete]
            for binary in binaries:
                actual = run([binary, '--native-main10' if fmt == 'yuv420p10le' else '--native'], cwd=root).decode().splitlines()
                assert actual == expected, (binary, actual, expected)
                print('PASS', binary.name, label, 'native seek, rewind and pixel ownership')
        for fmt, codec, origin in [('yuv420p', 'libx264', 0), ('yuv420p10le', 'libx264', 0),
                                  ('yuv422p12le', 'ffv1', 0), ('yuv444p16le', 'ffv1', 0),
                                  ('yuv420p', 'libx264', 7.25)]:
            clip = root / 'clip.media'
            run([args.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i',
                 'testsrc2=size=48x32:rate=24:duration=1', '-pix_fmt', fmt,
                 '-c:v', codec, '-threads', '2', '-output_ts_offset', origin, '-f', 'matroska', clip])
            pixels = run([args.ffmpeg, '-v', 'error', '-i', clip, '-pix_fmt', fmt, '-f', 'rawvideo', '-'])
            assert len(pixels) % 24 == 0
            expected = [f'frames=24 hash={checksum(pixels)}',
                        f'frames=11 hash={checksum(pixels[len(pixels)//24*13:])}', 'worker lifecycle passed']
            for binary in binaries:
                if fmt == 'yuv420p' and origin == 0:
                    run([binary, '--order'], cwd=root)
                actual = run([binary], cwd=root).decode().splitlines()
                assert actual == expected, (fmt, binary, actual, expected)
                print('PASS', binary.name, fmt, 'origin', origin, 'pixels, EOF, preroll, seeks, bounds, retained ownership and stop')


if __name__ == '__main__':
    main()
