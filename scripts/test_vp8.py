"""Differential native VP8, IVF and WebM tests. Optional pinned libvpx corpus."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from probe_status import INVALID_INPUT, UNSUPPORTED


def run(*args):
    return subprocess.check_output(args, timeout=150)


def unpack_ivf(data):
    packets = []
    pos = 32
    while pos < len(data):
        size, pts = struct.unpack_from('<IQ', data, pos)
        packets.append((pts, data[pos+12:pos+12+size]))
        pos += 12 + size
    assert pos == len(data)
    return packets


def vint(value):
    n = next(n for n in range(1, 9) if value < (1 << (7*n))-1)
    return ((1 << (7*n)) | value).to_bytes(n, 'big')


def element(tag, content):
    if isinstance(content, int):
        content = content.to_bytes(max(1, (content.bit_length()+7)//8), 'big')
    return tag.to_bytes((tag.bit_length()+7)//8, 'big') + vint(len(content)) + content


def webm(clusters, *, cues=True, default_duration=0, unknown=False, codec=b'V_VP8'):
    header = element(0x1a45dfa3, element(0x4282, b'webm'))
    tracks = element(0x1654ae6b, element(0xae, element(0xd7, 1) + element(0x83, 1) +
                     element(0x86, codec) + (element(0x23e383, default_duration) if default_duration else b'') +
                     element(0xe0, element(0xb0, 96) + element(0xba, 64))))
    data = element(0x1549a966, element(0x2ad7b1, 1000000)) + tracks
    points = []
    for tick, blocks in clusters:
        points.append(element(0xbb, element(0xb3, tick) + element(0xb7, element(0xf7, 1) + element(0xf1, len(data)))))
        body = element(0xe7, tick) + b''.join(blocks)
        data += (bytes.fromhex('1f43b675ff') + body if unknown else element(0x1f43b675, body))
    if cues:
        data += element(0x1c53bb6b, b''.join(points))
    return header + (bytes.fromhex('18538067ff') + data if unknown else element(0x18538067, data))


def tests(root, a):
    ivf = root / 'clip.ivf'
    film = root / 'clip.webm'
    def encode(path, pattern, n, *options):
        run(a.ffmpeg, '-v', 'error', '-y', '-f', 'lavfi', '-i', pattern, '-frames:v', str(n),
            '-pix_fmt', 'yuv420p', '-c:v', 'libvpx', '-threads', '2', *options, path)

    def reference(path, codec='vp8'):
        return run(a.ffmpeg, '-v', 'error', '-c:v', codec, '-i', path, '-fps_mode', 'passthrough', '-pix_fmt', 'yuv420p', '-f', 'rawvideo', '-')

    for profile, slices in enumerate((1, 2, 4, 8)):
        encode(ivf, 'testsrc2=s=96x64:r=25', 24, '-profile:v', str(profile), '-slices', str(slices), '-g', '6')
        expected = reference(ivf)
        assert run(a.decoder, '--retry', ivf) == expected == reference(ivf, 'libvpx')
        run(a.ffmpeg, '-v', 'error', '-y', '-i', ivf, '-f', 'lavfi', '-i', 'sine=duration=1',
            '-map', '0:v', '-map', '1:a', '-c:v', 'copy', '-c:a', 'libopus', film)
        assert run(a.decoder, film) == expected
        pts = json.loads(run(a.ffprobe, '-v', 'error', '-select_streams', 'v', '-show_frames',
                             '-show_entries', 'frame=pts_time', '-of', 'json', film))['frames']
        timing = [list(map(int, line.split())) for line in run(a.decoder, '--timestamps', film).splitlines()]
        assert [r[0] for r in timing] == [round(float(f['pts_time'])*1e9) for f in pts]
        for tick in (0, 235, 701, 2000):
            index = sum(t[0] < tick*1000000 for t in timing)
            assert run(a.decoder, '--seek-ms', str(tick), film) == expected[index*96*64*3//2:]
        if a.player:
            assert int(run(a.player, '--media-engine', 'native', '--probe', film)) == len(pts)
            tracks = run(a.player, '--media-engine', 'native', '--list-tracks', film)
            assert b'codec=vp8' in tracks and b'codec=opus' in tracks and b'selectable with --aid' in tracks

    patch = ('smptebars=s=226x98:r=25[bg];testsrc2=s=32x32:r=25[fg];'
             "[bg][fg]overlay=x='mod(12*n,180)':y=33")
    encode(ivf, patch, 30, '-g', '12', '-slices', '4')
    assert run(a.decoder, '--retry', ivf) == reference(ivf, 'libvpx')

    encode(ivf, 'testsrc=s=65x49:r=25', 10)
    assert run(a.decoder, ivf) == reference(ivf)
    odd = ivf.read_bytes()
    encode(ivf, 'testsrc2=s=96x64:r=25', 30, '-g', '6', '-slices', '4')
    data = ivf.read_bytes()
    resized = root / 'resize.ivf'
    resized.write_bytes(data + odd[32:])
    (root/'odd.ivf').write_bytes(odd)
    assert run(a.decoder, '--retry', resized) == reference(ivf) + reference(root/'odd.ivf')

    packets = unpack_ivf(data)
    raw = reference(ivf)
    frame = 96*64*3//2
    blocks = []
    for i, (_, packet) in enumerate(packets[:6]):
        if i == 2:
            packet = bytes([packet[0] & ~16]) + packet[1:]
        relative = (3 if i == 2 else i)*40-40
        block = b'\x81' + struct.pack('>hB', relative, 0x80 if i == 0 else 0) + packet
        blocks.append(element(0xa0, element(0xa1, block) + element(0x9b, 40)) if i == 5 else element(0xa3, block))
    film.write_bytes(webm([(40, blocks)], cues=False, unknown=True))
    assert run(a.decoder, film) == raw[:frame*2]+raw[frame*3:frame*6]
    assert run(a.decoder, '--seek-ms', '100', film) == raw[frame*3:frame*6]
    times = [list(map(int, s.split()))[:2] for s in run(a.decoder, '--timestamps', film).splitlines()]
    assert times == [[0,40000000],[40000000,80000000],[120000000,40000000],[160000000,40000000],[200000000,40000000]]

    groups = [(40+240*g, blocks) for g in range(22)]
    film.write_bytes(webm(groups, cues=False, unknown=True))
    visible = raw[:2*frame] + raw[3*frame:6*frame]
    for mode in ('--seek-ms', '--warm-seek-ms'):
        assert run(a.decoder, mode, '4675', film) == visible[2*frame:] + visible*2

    film.write_bytes(webm(groups[:1]).replace(b'V_VP8', b'V_VP9'))
    assert subprocess.run([a.decoder, film], stdout=subprocess.DEVNULL, timeout=20).returncode == UNSUPPORTED
    if a.player:
        assert b'codec=vp9' in run(a.player, '--media-engine', 'native', '--list-tracks', film)

    key = packets[0][1]
    for flag in (2, 4, 6):
        length = len(key)
        lengths = {2: (b'\xff'*(length//255)+bytes([length%255]))*2,
                   4: b'', 6: vint(length)+b'\xbf'}[flag]
        block = b'\x81\x00\x00'+bytes([128+flag,2])+lengths+key*3
        film.write_bytes(webm([(0,[element(0xa3, block)])], default_duration=40000000))
        assert run(a.decoder, film) == raw[:frame]*3
        assert run(a.decoder,'--seek-ms','40',film) == raw[:frame]*2
        group = element(0xa0, element(0xa1, block) + element(0x9b, 1))
        film.write_bytes(webm([(0, [group])]))
        times = [list(map(int, line.split()))[:2] for line in run(a.decoder, '--timestamps', film).splitlines()]
        assert times == [[0,333333],[333333,333333],[666666,333334]]

    for size in ('16x16', '16x48', '8x8', '2x34'):
        encode(ivf, f'testsrc2=s=64x64:r=25,scale={size.replace("x", ":")}', 8)
        assert run(a.decoder, ivf) == reference(ivf), size

    encode(ivf, 'testsrc2=s=1280x720:r=25', 6, '-slices', '4', '-b:v', '4M')
    assert run(a.decoder, ivf) == reference(ivf)
    for broken in (b'DKIF', data[:38], data[:-137]):
        ivf.write_bytes(broken)
        result = subprocess.run([a.decoder, ivf], stdout=subprocess.DEVNULL, timeout=20)
        assert result.returncode == INVALID_INPUT, result.returncode


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for arg in ('decoder', 'ffmpeg', 'ffprobe'):
        p.add_argument('--'+arg, required=True)
    p.add_argument('--player')
    p.add_argument('--vectors', type=Path, default=os.environ.get('BULGAWATCH_VP8_VECTORS'))
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        tests(Path(directory), a)
    if a.vectors:
        manifest = Path(__file__).with_name('vp8-vectors.sha1')
        for line in manifest.read_text().splitlines():
            digest, filename = line.split()
            path = a.vectors / filename.lstrip('*')
            assert hashlib.sha1(path.read_bytes()).hexdigest() == digest, filename
            native = run(a.decoder, path)
            reference = run(a.ffmpeg, '-v', 'error', '-c:v', 'libvpx', '-i', path,
                            '-fps_mode', 'passthrough', '-f', 'rawvideo', '-')
            assert native == reference, filename
    print('VP8 differential checks passed')


if __name__ == '__main__':
    main()
