"""Pictures from the video hardware are the same as from the processor, also after seeks and damage.
Without such hardware the decoder must fall back, so the comparison holds on any computer."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import struct
import subprocess
import tempfile

import test_hevc

NOISE = 'testsrc2=size=1280x720:rate=25,noise=alls=9:allf=t'
CLIPS = {
    'h264.mp4': (NOISE, 'yuv420p', ['-c:v', 'libx264', '-bf', '3', '-g', '30']),
    'hevc.mkv': (NOISE, 'yuv420p10le', ['-c:v', 'libx265', '-x265-params', 'log-level=none:keyint=30']),
    'lists.mp4': (NOISE, 'yuv420p', ['-c:v', 'libx265', '-tag:v', 'hvc1', '-x265-params', 'log-level=none:keyint=30:scaling-list=default']),
    'vp9.webm': (NOISE, 'yuv420p', ['-c:v', 'libvpx-vp9', '-deadline', 'realtime', '-cpu-used', '8', '-g', '30']),
    'hidden.webm': ('testsrc2=size=1280x720:rate=25', 'yuv420p', ['-c:v', 'libvpx-vp9', '-cpu-used', '5', '-auto-alt-ref', '6', '-lag-in-frames', '25', '-g', '30', '-b:v', '2M']),
    'vp9-10.mp4': ('testsrc2=size=853x481:rate=25', 'yuv420p10le', ['-c:v', 'libvpx-vp9', '-deadline', 'realtime', '-cpu-used', '8', '-g', '30', '-colorspace', 'bt470bg', '-color_range', 'pc']),
    'container.mkv': (NOISE, 'yuv420p', ['-c:v', 'libx264', '-g', '30', '-aspect', '4:3', '-color_primaries', 'bt2020', '-color_trc', 'smpte2084', '-colorspace', 'bt2020nc',
        '-bsf:v', 'h264_metadata=colour_primaries=1:transfer_characteristics=1:matrix_coefficients=1:sample_aspect_ratio=1/1']),
    'cropped.mkv': ('testsrc2=size=1278x718:rate=25', 'yuv420p', ['-c:v', 'libx264', '-g', '30']),
    'full-range.mp4': ('testsrc2=size=1280x720:rate=25', 'yuvj420p', ['-c:v', 'libx264', '-g', '30']),
    'cropped-left.mp4': ('testsrc2=size=1280x720:rate=25', 'yuv420p', ['-c:v', 'libx264', '-g', '30', '-bsf:v',
        'h264_metadata=crop_left=16:crop_right=8:crop_top=6:crop_bottom=4']),
    'open.mp4': (NOISE, 'yuv420p', ['-c:v', 'libx265', '-tag:v', 'hvc1', '-x265-params', 'log-level=none:keyint=30:open-gop=1:bframes=4']),
    'stream.ts': (NOISE, 'yuv420p', ['-c:v', 'libx264', '-bf', '3', '-g', '30']),
    'h422.mp4': (NOISE, 'yuv422p', ['-c:v', 'libx264']),
    'small.mp4': ('testsrc2=size=320x180:rate=25', 'yuv420p', ['-c:v', 'libx264']),
}


def ivf_packets(data):
    at = 32
    while at < len(data):
        size = struct.unpack_from('<I', data, at)[0]
        yield data[at+12:at+12+size]
        at += 12+size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('ffmpeg', 'ffprobe', 'decoder'):
        parser.add_argument('--' + name, required=True)
    parser.add_argument('--native', action='store_true', help="The decoder is Bulga's own engine")
    args = parser.parse_args()
    modes = ('auto', 'on', 'direct') if args.native else ('auto', 'on')
    clips = [name for name in CLIPS if name != 'h422.mp4' or not args.native]

    looks = {}

    def decode(path, mode, *start):
        r = subprocess.run([args.decoder, path, mode, *start], capture_output=True, timeout=60)
        assert r.returncode == 0, (path.name, mode, r.returncode, r.stderr[-500:])
        *others, last = r.stderr.decode(errors='replace').strip().split('\n')
        count, _, device = last.partition(' ')
        looks[path.name, mode, *start] = [line for line in others if line.startswith('look ')]
        return r.stdout, int(count), device.strip()

    def check(root, name):
        source, pixels, codec = CLIPS[name]
        path = root/name
        for number in ('1', '2') if name == 'hidden.webm' else ('',):
            passes = ['-pass', number, '-passlogfile', root/name] if number else []
            subprocess.run([args.ffmpeg, '-nostdin', '-y', '-v', 'error', '-f', 'lavfi', '-i', source, '-t', '2', '-pix_fmt', pixels, *codec, *passes, path],
                           check=True, timeout=60)
        expected = subprocess.run([args.ffmpeg, '-nostdin', '-v', 'error', '-i', path, '-f', 'rawvideo', 'pipe:1'], check=True, capture_output=True, timeout=60).stdout
        assert decode(path, 'off') == (expected, 50, ''), name
        used = {mode: decode(path, mode) for mode in modes}
        for mode, result in used.items():
            if name == 'cropped-left.mp4' and not args.native and result[2] == 'videotoolbox':
                return f'{name}: FFmpeg loses the position with videotoolbox'
            assert result[:2] == (expected, 50), (name, mode, result[1:])
            assert looks[name, mode] == looks[name, 'off'], (name, mode, looks[name, mode], looks[name, 'off'])
        if name in ('small.mp4', 'h422.mp4'):
            assert used['auto'][2] == '', (name, used['auto'][2])
        frame = len(expected)//50
        assert decode(path, 'on', '1.4')[0] == expected[35*frame:], name
        if name in ('h264.mp4', 'hevc.mkv'):
            rows = json.loads(subprocess.run([args.ffprobe, '-v', 'error', '-select_streams', 'v', '-show_entries', 'packet=pos,size', '-of', 'json', path],
                                             check=True, capture_output=True, timeout=60).stdout)['packets']
            for packet, same in (20, 12), (1, 0):
                at, size = int(rows[packet]['pos']), int(rows[packet]['size'])
                data = bytearray(path.read_bytes())
                data[at+size//4:at+size] = bytes(size-size//4)
                bad = root/f'damaged-{packet}-{name}'
                bad.write_bytes(data)
                plain, device = decode(bad, 'off'), decode(bad, 'on')
                # Vulkan can hide damage without telling, and shows every picture then.
                assert plain[1] == device[1] or device[1:] == (50, 'vulkan'), (name, packet, plain[1:], device[1:])
                assert plain[0][:same*frame] == device[0][:same*frame] and plain[0][-16*frame:] == device[0][-16*frame:], (name, packet)
        return f"{name}: {used['on'][2] or 'no hardware'}"

    def check_sizes(root):
        films = []
        for i, size in enumerate(('1280x720', '641x361', '1280x720', '1920x1080')):
            path = root/f'size-{i}.ivf'
            subprocess.run([args.ffmpeg, '-nostdin', '-y', '-v', 'error', '-f', 'lavfi', '-i', f'testsrc2=size={size}:rate=25', '-t', '0.4', '-pix_fmt', 'yuv420p',
                            '-c:v', 'libvpx-vp9', '-deadline', 'realtime', '-cpu-used', '8', path], check=True, timeout=60)
            films.append(path.read_bytes())
        parts = [list(ivf_packets(film)) for film in films]
        smaller = parts[0][:1]+parts[1]+parts[2]
        device = decode(root/'vp9.webm', 'on')[2]
        for name, packets in ('smaller.ivf', smaller), ('larger.ivf', smaller+parts[3]):
            path = root/name
            path.write_bytes(films[0][:32]+b''.join(struct.pack('<IQ', len(p), i)+p for i, p in enumerate(packets)))
            plain = decode(path, 'off')
            assert plain[1:] == (len(packets), ''), (name, plain[1:])
            for mode in modes:
                result = decode(path, mode)
                assert result[:2] == plain[:2] and looks[name, mode] == looks[name, 'off'], (name, mode, looks[name, mode], looks[name, 'off'])
                assert result[2] == (device if name == 'smaller.ivf' else ''), (name, mode, result[2])
        return 'changing sizes'

    def check_written(root):
        device = decode(root/'lists.mp4', 'on')[2]
        # The main profiles allow no tiles below 256 by 64. Hardware need not decode them right.
        for name, allowed, options in (('tiles', True, dict(columns=(8, 12, 20), rows=(5, 18))), ('narrow', False, dict(columns=(1, 2, 37), rows=(23,))),
                                       ('low', False, dict(columns=(40,), rows=(1, 22))), ('tile-segments', True, dict(columns=(8, 32), rows=(2, 21), dependent='any', raw=(7, 8, True))),
                                       ('rows', True, dict(slices='one', dependent='rows', wavefronts=True, raw=(8, 8, False))), ('segments', True, dict(dependent='any', wavefronts=True, raw=(5, 6, True)))):
            stream = test_hevc.Stream(name, 1280, 720, 5, lists=(test_hevc.random_lists(name), test_hevc.random_lists(name+' picture')), **options)
            for _ in range(8):
                stream.picture()
            path = test_hevc.mux(args, root, name, stream.data)
            plain = decode(path, 'off')
            assert plain[1:] == (8, '') and plain[0] == subprocess.run([args.ffmpeg, '-nostdin', '-v', 'error', '-i', path, '-f', 'rawvideo', 'pipe:1'],
                                                                       check=True, capture_output=True, timeout=60).stdout, name
            for mode in modes:
                result = decode(path, mode)
                assert result[:2] == plain[:2] and looks[name+'.mp4', mode] == looks[name+'.mp4', 'off'], (name, mode, result[1:])
                assert allowed == (result[2] == device) or not device or device == 'videotoolbox', (name, mode, result[2])
        return 'tiles, slice segments and raw blocks'

    with tempfile.TemporaryDirectory(prefix='bulgawatch-hardware-') as directory, ThreadPoolExecutor(3) as pool:
        for line in pool.map(lambda name: check(Path(directory), name), clips):
            print('PASS', line)
        if args.native:
            print('PASS', check_sizes(Path(directory)))
            print('PASS', check_written(Path(directory)))


if __name__ == '__main__':
    main()
