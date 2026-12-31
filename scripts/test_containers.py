#!/usr/bin/env python3
"""Check native container readers and writers against FFmpeg."""
import argparse
import array
import errno
import hashlib
import json
import math
import os
import re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import struct
import subprocess
import tempfile
import traceback

from probe_status import UNSUPPORTED

ROOT = Path(__file__).resolve().parent.parent


def run(*cmd):
    result = subprocess.run(cmd, capture_output=True, timeout=60)
    if result.returncode:
        raise AssertionError(f'{cmd} exited with {result.returncode}\n{result.stdout[-500:]}\n{result.stderr.decode(errors="replace")}')
    return result.stdout


def ffmpeg(args, *opts):
    return run(args.ffmpeg, '-nostdin', '-y', '-v', 'error', *opts)


def box(data, kind):
    at = data.index(kind)
    size, = struct.unpack_from('>I', data, at-4)
    return data[at+4:at-4+size]


BT709 = 'setparams=color_primaries=bt709:color_trc=bt709:colorspace=bt709:range=tv'
VIDEO = {
    'baseline': ('h264', 'yuv420p', ['-c:v', 'libx264', '-profile:v', 'baseline']),
    'high': ('h264', 'yuv420p', ['-c:v', 'libx264', '-bf', '3', '-x264-params', 'b-pyramid=normal']),
    'high10': ('h264', 'yuv420p10le', ['-c:v', 'libx264']),
    'high422': ('h264', 'yuv422p', ['-c:v', 'libx264', '-x264-params', 'cqm=jvt']),
    'interlaced': ('h264', 'yuv420p', ['-c:v', 'libx264', '-flags', '+ildct+ilme', '-x264-params',
                                      'tff=1:nal-hrd=cbr:bitrate=400:vbv-maxrate=400:vbv-bufsize=400']),
    'main': ('hevc', 'yuv420p', ['-c:v', 'libx265', '-x265-params', 'log-level=none:bframes=4']),
    'main10': ('hevc', 'yuv420p10le', ['-c:v', 'libx265', '-x265-params', 'log-level=none:scaling-list=default:hrd=1:vbv-maxrate=500:vbv-bufsize=500']),
    'main444': ('hevc', 'yuv444p', ['-c:v', 'libx265', '-x265-params', 'log-level=none']),
}


def configuration(args, root, name):
    codec, pixels, options = VIDEO[name]
    raw = root/f'{name}.{codec}'
    movie = root/f'{name}-config.mp4'
    ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=24000/1001:duration=0.5', '-vf', f'format={pixels},setsar=4/3,{BT709}',
           *options, raw)
    ffmpeg(args, '-i', raw, '-c', 'copy', movie)
    lines = run(args.bits, f'--{codec}', raw).decode().splitlines()
    fields = lines[0].split()
    assert fields[1:8] == ['322', '184', '4:3', '1', '1', '1', '1'], (name, lines[0])
    num, den = map(int, lines[-1].split()[1:])
    assert num*1001 == den*24000, (name, lines[-1])
    actual = bytes(map(int, lines[1:-1]))
    expected = box(movie.read_bytes(), b'avcC' if codec == 'h264' else b'hvcC')
    if codec == 'hevc':
        # FFmpeg fills in optional segmentation, parallelism and frame-rate hints, and can keep SEI arrays.
        def fixed(record):
            return record[:13]+record[16:19]
        def sets(record):
            found, at = [], 23
            for _ in range(record[22]):
                kind, count = struct.unpack_from('>BH', record, at)
                at += 3
                for _ in range(count):
                    size, = struct.unpack_from('>H', record, at)
                    if kind & 63 in (32, 33, 34):
                        found.append(record[at+2:at+2+size])
                    at += 2+size
            return found
        assert fixed(actual) == fixed(expected) and sets(actual) == sets(expected), (name, actual.hex(), expected.hex())
        assert actual[21] & 0x3f == expected[21] & 0x3f, (name, actual[21], expected[21])
    else:
        assert actual == expected, (name, actual.hex(), expected.hex())


def vpx_configuration(args, root):
    for codec, encoder, pixels in (('av1', 'libsvtav1', 'yuv420p10le'), ('vp9', 'libvpx-vp9', 'yuv420p'), ('vp9', 'libvpx-vp9', 'yuv444p10le')):
        movie = root/f'{codec}-{pixels}-config.mp4'
        raw = root/f'{codec}-{pixels}.ivf'
        ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=24:duration=0.2', '-vf', f'format={pixels},{BT709}',
               '-c:v', encoder, movie)
        ffmpeg(args, '-i', movie, '-c', 'copy', raw)
        if codec == 'av1':
            # SVT-AV1's extradata differs from the sequence header in its own stream.
            ffmpeg(args, '-i', raw, '-c', 'copy', movie)
        data = raw.read_bytes()
        first = root/f'{codec}-{pixels}.frame'
        first.write_bytes(data[44:44+struct.unpack_from('<I', data, 32)[0]])
        lines = run(args.bits, f'--{codec}', first).decode().splitlines()
        assert lines[0].split()[1:3] == ['322', '184'], lines[0]
        actual = bytes(map(int, lines[1:]))
        expected = box(movie.read_bytes(), b'av1C' if codec == 'av1' else b'vpcC')
        if codec == 'vp9':
            # A level is a declared limit, not a property of the bitstream.
            expected = expected[4:]
            assert actual[0] == expected[0] and actual[2:] == expected[2:], (pixels, actual.hex(), expected.hex())
        else:
            assert actual[:4] == expected[:4], (actual.hex(), expected.hex())
            assert actual[4:] == expected[4:4+len(actual)-4], (actual.hex(), expected.hex())


PLAYED = {
    'h264': ['-c:v', 'libx264', '-bf', '3', '-g', '20', '-x264-params', 'b-pyramid=normal'],
    'h264-open': ['-c:v', 'libx264', '-bf', '3', '-g', '20', '-x264-params', 'open-gop=1'],
    'hevc': ['-c:v', 'libx265', '-x265-params', 'log-level=none:bframes=4:keyint=20:open-gop=1'],
    'hevc10': ['-c:v', 'libx265', '-pix_fmt', 'yuv420p10le', '-x265-params', 'log-level=none:keyint=20:open-gop=0'],
    'vp9': ['-c:v', 'libvpx-vp9', '-g', '20', '-b:v', '200k', '-auto-alt-ref', '1', '-lag-in-frames', '16'],
}


def without_index(args, source, target):
    target.write_bytes(ffmpeg(args, '-i', source, '-c', 'copy', '-f', 'matroska', 'pipe:1'))


def video_playback(args, root, name):
    movie, mkv, piped = (root/f'{name}-play{suffix}' for suffix in ('.mp4', '.mkv', '-piped.mkv'))
    ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=24000/1001', '-frames:v', '90',
           '-pix_fmt', 'yuv420p', *PLAYED[name], movie)
    ffmpeg(args, '-i', movie, '-c', 'copy', mkv)
    without_index(args, mkv, piped)
    pixels = 'yuv420p10le' if name == 'hevc10' else 'yuv420p'
    expected = ffmpeg(args, '-i', movie, '-f', 'rawvideo', '-pix_fmt', pixels, 'pipe:1')
    files = [movie] if name == 'vp9' else [movie, mkv, piped]
    scale = int(run(args.ffprobe, '-v', 'error', '-select_streams', 'v', '-show_entries', 'stream=time_base', '-of', 'csv=p=0', movie).decode().split('/')[1])
    size = len(expected)//90
    for path in files:
        assert run(args.video, path) == expected, path.name
    for frame in (0, 7, 23, 41, 66, 89):
        seconds = (frame+.5)*1001/24000
        for option in ('--seek-tick', '--warm-seek-tick'):
            found = [run(args.video, option, str(int(seconds*(scale if path == movie else 10**9))), path) for path in files]
            assert all(output == found[0] for output in found), (name, frame, option, [len(f)//size for f in found])
            assert found[0] and expected.endswith(found[0]) and len(found[0]) >= len(expected)-frame*size, (name, frame)


SOUND = {
    'aac': (44100, ['-c:a', 'aac', '-b:a', '128k'], 40),
    'mp3': (44100, ['-c:a', 'libmp3lame', '-b:a', '128k'], 60),
    'mp3-low': (22050, ['-c:a', 'libmp3lame', '-b:a', '64k'], 60),
    'opus': (48000, ['-c:a', 'libopus', '-b:a', '96k'], 60),
}


def snr(expected, actual):
    noise = sum((a-b)**2 for a, b in zip(expected, actual))
    return 10*math.log10(sum(a*a for a in expected)/max(noise, 1e-20))


def floats(data):
    return array.array('f', data)


def audio_playback(args, root, name):
    rate, options, limit = SOUND[name]
    movie, mkv, piped = (root/f'{name}-play{suffix}' for suffix in ('.mp4', '.mkv', '-piped.mkv'))
    samples = rate*2+123
    ffmpeg(args, '-f', 'lavfi', '-i', f'aevalsrc=0.3*sin(2*PI*(300+200*t)*t)|0.2*sin(2*PI*700*t)*sin(5*t):s={rate}',
           '-af', f'atrim=end_sample={samples}', *options, movie)
    ffmpeg(args, '-i', movie, '-c', 'copy', mkv)
    without_index(args, mkv, piped)
    for path in (movie, mkv, piped):
        if name == 'opus' and path != movie:
            continue
        expected = floats(ffmpeg(args, '-i', path, '-f', 'f32le', '-c:a', 'pcm_f32le', 'pipe:1'))
        actual = floats(run(args.audio, path))
        quality = snr(expected, actual)
        # MP4 states the exact length. FFmpeg plays the encoder's padding after it.
        length = samples if path == movie else len(expected)//2
        assert len(actual) == 2*length and quality > limit, (path.name, len(actual)//2, len(expected)//2, samples, quality)
        for sample in (0, 5000, rate, 2*rate-700):
            for option in ('--seek', '--warm'):
                sought = floats(run(args.audio, path, option, str(sample)))
                reference = actual[2*sample:]
                assert len(sought) == len(reference), (path.name, option, sample, len(sought), len(reference))
                # AAC noise substitution and Opus prediction only converge after a restart.
                # A misplaced start would match better when shifted.
                floor = {'aac': 35, 'opus': 18}.get(name, 100)
                assert snr(reference, sought) > max(snr(reference[2:], sought[:-2]), snr(reference[:-2], sought[2:]))+3
                assert snr(reference, sought) > floor, (path.name, option, sample, snr(reference, sought))


def listing(args, path, *at):
    lines = run(args.reader, '--packets', path, *map(str, at)).decode().splitlines()
    streams = [line.split() for line in lines if line.startswith('stream')]
    duration = next(int(line.split()[1]) for line in lines if line.startswith('duration'))/1e6
    return streams, duration, [tuple(map(int, line.split())) for line in lines if line[0].isdigit()]


def probed(args, path, stream):
    text = run(args.ffprobe, '-v', 'error', '-select_streams', stream, '-show_data_hash', 'crc32',
               '-show_entries', 'packet=pts,flags,size,data_hash', '-of', 'csv=p=0', path).decode()
    rows = [line.split(',') for line in text.split()]
    return [(int(pts) if pts != 'N/A' else None, int('K' in flags), int(size), int(crc.split(':')[1], 16))
            for pts, size, flags, crc, *_ in rows]


def seeks(args, path, option, whole, unit, seconds, floor=None):
    for at in seconds:
        for mode in (option, option+'-warm'):
            part = run(args.reader, mode, path, str(int(at*1000)))
            if floor is None:
                assert part and whole.endswith(part), (path.name, mode, at, len(part)//unit, len(whole)//unit)
            else:
                assert part, (path.name, mode, at)
                tail = floats(whole[-len(part):])
                assert snr(tail, floats(part)) > floor, (path.name, mode, at, snr(tail, floats(part)))


TONE = 'aevalsrc=0.3*sin(2*PI*(300+200*t)*t)|0.2*sin(2*PI*700*t)*sin(5*t):s={}'


def adts(args, root):
    path = root/'tone.aac'
    ffmpeg(args, '-f', 'lavfi', '-i', TONE.format(44100)+':d=2', '-c:a', 'aac', path)
    _, duration, packets = listing(args, path)
    expected = probed(args, path, 'a')
    assert [p[5]+7 for p in packets] == [p[2] for p in expected]
    assert [p[1] for p in packets] == [1024*i for i in range(len(expected))] and duration == round(1024e6*len(packets)/44100//1)/1e6
    whole = run(args.reader, '--audio', path)
    reference = ffmpeg(args, '-i', path, '-f', 'f32le', 'pipe:1')
    assert len(whole) == len(reference) and snr(floats(reference), floats(whole)) > 40
    seeks(args, path, '--audio', whole, 8, (0, .3, 1.2, 1.9), 35)
    data = path.read_bytes()
    tagged = root/'tagged.aac'
    tagged.write_bytes(b'ID3\4\0\0\0\0\1\0'+bytes(128)+data+b'TAG'+bytes(125))
    assert listing(args, tagged)[2] == packets
    offset = sum(p[2] for p in expected[:20])
    damaged = root/'damaged.aac'
    damaged.write_bytes(data[:offset]+b'\0'*50+data[offset+50:-9])
    assert [p[6] for p in listing(args, damaged)[2]] == [p[6] for p in packets[:20]+packets[21:-1]]


def wav(args, root):
    for codec, bits in (('pcm_u8', 8), ('pcm_s16le', 16), ('pcm_s24le', 24), ('pcm_s32le', 32), ('pcm_f32le', 32), ('pcm_f64le', 64)):
        for extra in ([], ['-rf64', 'always'], ['-channel_layout', 'mono']):
            path = root/f'{codec}{len(extra) and extra[0]}.wav'
            ffmpeg(args, '-f', 'lavfi', '-i', TONE.format(48000)+':d=2', '-ac', '1' if 'mono' in extra else '2', '-c:a', codec, *extra, path)
            streams, duration, packets = listing(args, path)
            channels = 1 if 'mono' in extra else 2
            assert streams[0][5:7] == ['48000', str(channels)] and duration == 2 and sum(p[3] for p in packets) == 96000, path.name
            assert all(p[5] == p[3]*channels*bits//8 for p in packets)
            whole = run(args.reader, '--audio', path)
            assert whole == ffmpeg(args, '-i', path, '-f', 'f32le', 'pipe:1'), path.name
        for at in (0, 1, 1.5):
            assert run(args.reader, '--audio', path, str(int(at*1000))) == whole[int(at*48000)*4*channels:]
    data = bytearray((root/'pcm_s16le0.wav').read_bytes())
    at = data.index(b'data')
    data[at+4:at+8] = b'\xff'*4
    cut = root/'cut.wav'
    cut.write_bytes(data[:-1001])
    assert sum(p[3] for p in listing(args, cut)[2]) == 96000-251


def frames(args, root):
    for name, options, suffix in (('vp8', ['-c:v', 'libvpx', '-auto-alt-ref', '1', '-lag-in-frames', '10'], 'ivf'),
                                  ('vp9', ['-c:v', 'libvpx-vp9'], 'ivf'), ('av1', ['-c:v', 'libsvtav1'], 'ivf'),
                                  ('av1', ['-c:v', 'libsvtav1'], 'obu')):
        path = root/f'frames-{name}.{suffix}'
        ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=25', '-frames:v', '60', '-pix_fmt', 'yuv420p', '-g', '20', *options, path)
        streams, duration, packets = listing(args, path)
        expected = probed(args, path, 'v')
        assert streams[0][2] == name and streams[0][4] == '322x184' and len(packets) == len(expected), (name, streams, len(packets), len(expected))
        tick = 48000 if suffix == 'obu' else 1
        assert [(p[1]*tick, p[4]) for p in packets] == [p[:2] for p in expected], (name, suffix)
        if name != 'av1':
            assert [p[5:7] for p in packets] == [p[2:] for p in expected], name
        whole = run(args.reader, '--video', path)
        assert whole == ffmpeg(args, '-i', path, '-f', 'rawvideo', '-pix_fmt', 'yuv420p', 'pipe:1'), (name, suffix)
        size = len(whole)//60
        seeks(args, path, '--video', whole, size, (0, .5, .9, 1.7, 2.39))
        assert len(run(args.reader, '--video', path, '1700')) == 20*size, (name, suffix)
        cut = root/f'cut-{name}.{suffix}'
        cut.write_bytes(path.read_bytes()[:-5])
        assert listing(args, cut)[2] == packets[:-1], (name, suffix)


def ogg(args, root):
    codecs = (('opus', ['-c:a', 'libopus'], 18), ('opus', ['-c:a', 'libopus', '-frame_duration', '60'], 18),
              ('vorbis', ['-c:a', 'vorbis', '-strict', '-2'], 100), ('vorbis', ['-c:a', 'vorbis', '-strict', '-2', '-q:a', '9'], 100))
    files = []
    for i, (codec, options, floor) in enumerate(codecs):
        path = root/f'tone{i}.ogg'
        files.append(path)
        ffmpeg(args, '-f', 'lavfi', '-i', TONE.format(48000)+':d=4', '-af', 'atrim=end_sample=150123', *options,
               '-metadata', 'title=Tone', path)
        streams, duration, packets = listing(args, path)
        expected = probed(args, path, 'a')
        # FFmpeg dates the first Vorbis packet, which has no sound, before zero.
        assert streams[0][2] == codec and [p[5:7] for p in packets] == [p[2:] for p in expected]
        assert [p[1] for p in packets][1:] == [p[0] for p in expected][1:], path.name
        whole = run(args.reader, '--audio', path)
        reference = ffmpeg(args, '-i', path, '-f', 'f32le', 'pipe:1')
        assert len(whole) == len(reference), (path.name, len(whole), len(reference))
        # FFmpeg's Vorbis output differs from libvorbis, which test_vorbis.py uses.
        assert codec == 'vorbis' or snr(floats(reference), floats(whole)) > 60, path.name
        assert abs(duration-len(whole)/8/48000) < 1e-5, (duration, len(whole)/8/48000)
        seeks(args, path, '--audio', whole, 8, (0, .01, .5, 1.7, 3.05), floor)
        data = bytearray(path.read_bytes())
        pages = [m.start() for m in re.finditer(b'OggS', data)]
        if len(pages) > 6:
            data[pages[3]+40] ^= 0x55
            damaged = root/f'damaged{i}.ogg'
            damaged.write_bytes(data)
            left = listing(args, damaged)[2]
            assert len(left) < len(packets) and left[-1][1:3] == packets[-1][1:3] and set(left[:20]) <= set(packets), path.name
        cut = root/f'cut{i}.ogg'
        cut.write_bytes(path.read_bytes()[:-300])
        assert 0 < len(listing(args, cut)[2]) < len(packets)
    for name, parts in (('same', (files[0], files[0])), ('mixed', (files[0], files[1])), ('vorbis', (files[2], files[3]))):
        path = root/f'chain-{name}.ogg'
        path.write_bytes(b''.join(part.read_bytes() for part in parts))
        lengths = [len(run(args.reader, '--audio', part)) for part in parts]
        whole = run(args.reader, '--audio', path)
        _, duration, _ = listing(args, path)
        assert len(whole) == sum(lengths), (name, len(whole), lengths)
        assert name == 'same' or abs(duration-len(whole)/8/48000) < 1e-5, (name, duration)
        assert snr(floats(run(args.reader, '--audio', parts[-1])), floats(whole[-lengths[-1]:])) > 18
        seeks(args, path, '--audio', whole, 8, (0, 2, 3.05) if name == 'same' else (0, 2, 3.2, 5.5), 18)
    both = root/'both.ogg'
    ffmpeg(args, '-i', files[0], '-i', files[2], '-map', '0', '-map', '1', '-c', 'copy', both)
    streams, _, packets = listing(args, both)
    assert [s[2] for s in streams] == ['opus', 'vorbis']
    for i, source in enumerate((files[0], files[2])):
        assert [p[1:] for p in packets if p[0] == i] == [p[1:] for p in listing(args, source)[2]], source.name
    other = root/'flac.ogg'
    ffmpeg(args, '-i', files[0], '-c:a', 'flac', other)
    streams, _, packets = listing(args, other)
    assert streams[0][2] == 'flac' and streams[0][-1] == 'playable=true' and [p[5] for p in packets] == [p[2] for p in probed(args, other, 'a')]


TRANSPORT = {
    'h264.ts': ('h264', 'aac', ['-c:v', 'libx264', '-bf', '3', '-c:a', 'aac'], []),
    'open.m2ts': ('h264', 'aac', ['-c:v', 'libx264', '-bf', '3', '-x264-params', 'open-gop=1', '-c:a', 'aac'], ['-mpegts_m2ts_mode', '1']),
    'wrap.ts': ('hevc', 'mp3', ['-c:v', 'libx265', '-x265-params', 'log-level=none:open-gop=1', '-c:a', 'libmp3lame'], ['-output_ts_offset', '95440.3']),
    'mpeg2.ts': ('mpeg2video', 'ac3', ['-c:v', 'mpeg2video', '-bf', '2', '-b:v', '2M', '-c:a', 'ac3'], []),
}


DAMAGED = {
    'h264.mp4': ['-c:v', 'libx264', '-bf', '3', '-g', '20', '-x264-params', 'b-pyramid=normal:scenecut=0'],
    'h264-open.mkv': ['-c:v', 'libx264', '-bf', '3', '-g', '20', '-x264-params', 'open-gop=1:scenecut=0'],
    'h264.mkv': ['-c:v', 'libx264', '-bf', '3', '-g', '20', '-x264-params', 'open-gop=1:scenecut=0'],
    'hevc.mp4': ['-c:v', 'libx265', '-x265-params', 'log-level=none:bframes=4:keyint=20:open-gop=1:scenecut=0'],
    'hevc.mkv': ['-c:v', 'libx265', '-x265-params', 'log-level=none:keyint=20:open-gop=0:scenecut=0'],
    'hev1.mp4': ['-c:v', 'libx265', '-tag:v', 'hev1', '-x265-params', 'log-level=none:keyint=20:open-gop=0:scenecut=0:repeat-headers=1'],
    'vp9.mp4': ['-c:v', 'libvpx-vp9', '-g', '20', '-b:v', '300k'],
    'vp9.webm': ['-c:v', 'libvpx-vp9', '-g', '20', '-b:v', '300k'],
    'vp8.webm': ['-c:v', 'libvpx', '-g', '20', '-b:v', '300k'],
    'av1.mp4': ['-c:v', 'libsvtav1', '-preset', '10', '-g', '20'],
    'av1.webm': ['-c:v', 'libsvtav1', '-preset', '10', '-g', '20'],
    'mpeg2.mkv': ['-c:v', 'mpeg2video', '-bf', '2', '-g', '20', '-b:v', '2M'],
    'mjpeg.mkv': ['-c:v', 'mjpeg', '-q:v', '5'],
}


def damage(args, root, name):
    path, bad = root/f'whole-{name}', root/f'damaged-{name}'
    count, width, height = 90, 322, 184
    if name in ('h264.mp4', 'hevc.mp4', 'av1.webm'):
        width, height = 1280, 720
    ffmpeg(args, '-f', 'lavfi', '-i', f'testsrc2=size={width}x{height}:rate=25', '-frames:v', str(count),
           '-pix_fmt', 'yuvj420p' if name == 'mjpeg.mkv' else 'yuv420p', *DAMAGED[name], path)
    mode = '--video' if name in ('h264-open.mkv', 'hevc.mkv', 'mjpeg.mkv') else '--film'
    size = width*height*3//2
    def pictures(file, *at):
        out = run(args.reader, mode, file, *at)
        assert len(out) % size == 0, name
        return [hashlib.md5(out[i:i+size]).digest() for i in range(0, len(out), size)]
    whole = pictures(path)
    assert len(whole) == count and len(set(whole)) > count-3, (name, len(whole))
    rows = json.loads(run(args.ffprobe, '-v', 'error', '-select_streams', 'v', '-show_entries', 'packet=pts_time,size,flags', '-of', 'json', path))['packets']
    times = sorted(float(p['pts_time']) for p in rows)
    data = path.read_bytes()
    stream, taken, found, places = ffmpeg(args, '-i', path, '-map', '0:v', '-c', 'copy', '-f', 'data', 'pipe:1'), 0, 0, []
    for row in rows:
        length = int(row['size'])
        found = data.index(stream[taken:taken+length], found)
        places.append((found, length))
        taken, found = taken+length, found+length
    for i in (3, 21, 22, 30, 39, 47, 58, 71, len(rows)-2):
        changed = bytearray(data)
        i = next(j for j in [*range(i, len(rows)), *range(i, 0, -1)] if places[j][1] > 60)
        at, length = places[i]
        changed[at:at+min(length, 200)-8] = b'\xff'*(min(length, 200)-8)
        bad.write_bytes(changed)
        left = pictures(bad)
        key = next((float(p['pts_time']) for p in rows[i+1:] if 'K' in p['flags']), None)
        after = 0 if key is None else sum(t >= key for t in times)
        order = iter(whole)
        assert all(any(w == p for w in order) for p in left), (name, i, len(left))
        assert after == 0 or left[-after:] == whole[-after:], (name, i, len(left), after)
        assert count-25 <= len(left) < count, (name, i, len(left))
        left = pictures(bad, str(int(float(rows[i]['pts_time'])*1000)))
        assert all(p in whole for p in left), (name, i)
        assert after == 0 or left[-after:] == whole[-after:], (name, i, len(left), after)


LOST_SOUND = {
    # Noise substitution would give other noise after a loss.
    **{f'aac.{kind}': ['-c:a', 'aac', '-aac_pns', '0'] for kind in ('mp4', 'ts', 'aac', 'mkv')},
    'mp3.mp3': ['-c:a', 'libmp3lame', '-b:a', '128k'], 'vbr.mp3': ['-c:a', 'libmp3lame', '-q:a', '4'],
    'mp3.mkv': ['-c:a', 'libmp3lame', '-b:a', '128k'], 'mp3.ts': ['-c:a', 'libmp3lame', '-b:a', '128k'],
    'mp2.ts': ['-c:a', 'mp2'], 'ac3.ts': ['-c:a', 'ac3'], 'ac3.mkv': ['-c:a', 'ac3'], 'eac3.mp4': ['-c:a', 'eac3'],
    'opus.webm': ['-c:a', 'libopus'], 'opus.ogg': ['-c:a', 'libopus'], 'opus.mp4': ['-c:a', 'libopus'],
    'vorbis.webm': ['-c:a', 'vorbis', '-strict', '-2'], 'vorbis.ogg': ['-c:a', 'vorbis', '-strict', '-2'],
    'flac.flac': ['-c:a', 'flac'], 'flac.mkv': ['-c:a', 'flac'], 'alac.mp4': ['-c:a', 'alac'],
}


def torn(data, places, i):
    at, length = places[i]
    end = places[min(i+3, len(places)-1)][0]
    cluster = data.rfind(b'\x1f\x43\xb6\x75', 0, at)
    for start, stop in ((at-7, at), (at+length//2, end+5), (cluster, cluster+8), (cluster, cluster+16)):
        changed = bytearray(data)
        changed[start:stop] = b'\xa5'*(stop-start)
        yield changed


def gaps(args, root, name):
    video = name in DAMAGED
    path, bad = root/f'gaps-{name}', root/f'torn-{name}'
    if video:
        ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=25', '-f', 'lavfi', '-i', TONE.format(48000), '-t', '4',
               '-pix_fmt', 'yuv420p', '-cluster_time_limit', '900', *DAMAGED[name], '-c:a', 'libopus', path)
        mode, unit = '--film', 322*184*3//2
    else:
        ffmpeg(args, '-f', 'lavfi', '-i', 'anoisesrc=r=48000:a=0.3:c=pink:seed=5,aformat=channel_layouts=stereo', '-t', '6',
               '-cluster_time_limit', '900', *LOST_SOUND[name], path)
        mode, unit = '--sound', 9600*8
    data, kind = path.read_bytes(), 'v' if video else 'a'
    whole = run(args.reader, mode, path)
    if name.endswith('mkv'):
        piped = root/f'live-{name}'
        without_index(args, path, piped)
        assert run(args.reader, mode, piped) == whole, name
    rows = json.loads(run(args.ffprobe, '-v', 'error', '-select_streams', kind, '-show_entries', 'packet=size,pts_time,flags', '-of', 'json', path))['packets']
    stream, places, taken, found = ffmpeg(args, '-i', path, '-map', f'0:{kind}', '-c', 'copy', '-f', 'data', 'pipe:1'), [], 0, 0
    for row in rows:
        size = int(row['size'])
        found = data.index(stream[taken:taken+size], found)
        places.append((found, size))
        taken, found = taken+size, found+size
    for part in (.3, .55, .8):
        i = int(len(rows)*part)
        for turn, changed in enumerate(torn(data, places, i)):
            bad.write_bytes(changed)
            left, label = run(args.reader, mode, bad), (name, part, turn)
            if video:
                keys = [float(r['pts_time']) for r in rows if 'K' in r['flags'] and float(r['pts_time']) > float(rows[i]['pts_time'])+1]
                after = sum(float(r['pts_time']) >= keys[0] for r in rows) if keys else 0
                assert left[len(left)-after*unit:] == whole[len(whole)-after*unit:], (*label, len(left)//unit, after)
                order = iter(whole[k:k+unit] for k in range(0, len(whole), unit))
                assert turn == 1 or all(any(w == left[k:k+unit] for w in order) for k in range(0, len(left), unit)), label
                assert len(left) >= len(whole)-52*unit, (*label, len(left)//unit)
            else:
                # Sound keeps its time. The samples can move by the millisecond that Matroska counts in.
                assert abs(len(left)-len(whole)) <= 96*4, (*label, len(left)//8, len(whole)//8)
                before = int(len(whole)*max(0, part-.3))//unit*unit
                assert left[:before] == whole[:before], label
                silent = left.count(bytes(8*48))
                assert silent < 1800, (*label, silent)
    bad.write_bytes(data[:len(data)*2//3])
    left = run(args.reader, mode, bad)
    assert len(whole)//2 < len(left) < len(whole)*3//4+unit and left[:len(whole)//2] == whole[:len(whole)//2], (name, len(left), len(whole))


def sound_damage(args, root, name):
    path, bad = root/f'sound-{name}', root/f'damaged-sound-{name}'
    ffmpeg(args, '-f', 'lavfi', '-i', 'anoisesrc=r=48000:a=0.3:c=pink:seed=5,aformat=channel_layouts=stereo', '-t', '6', *LOST_SOUND[name], path)
    whole = floats(run(args.reader, '--sound', path))
    assert abs(len(whole)//2-288000) < 3000, (name, len(whole)//2)
    form = ['-f', 'data'] if not name.endswith('.aac') else ['-c:a', 'copy', '-f', 'adts']
    stream = ffmpeg(args, '-i', path, '-map', '0:a', '-c', 'copy', *form, 'pipe:1')
    rows = [int(p['size']) for p in json.loads(run(args.ffprobe, '-v', 'error', '-select_streams', 'a', '-show_entries', 'packet=size', '-of', 'json', path))['packets']]
    data, taken, found, places = path.read_bytes(), 0, 0, []
    split = name.endswith(('.ts', '.ogg'))
    for length in rows:
        # Transport packets and Ogg pages can divide a packet, so look for its first bytes.
        head = stream[taken:taken+(min(length, 40) if split else length)]
        at = data.find(head, found)
        places.append((at, len(head)))
        taken, found = taken+length, max(found, at+1)
    for turn, part in enumerate((.2, .45, .7)):
        i = next(j for j in range(int(len(rows)*part), len(rows)) if places[j][0] >= 0 and places[j][1] > 30)
        for value in (0xff, 0x5a):
            changed = bytearray(data)
            at, length = places[i]
            changed[at:at+length] = bytes([value])*length
            bad.write_bytes(changed)
            left = floats(run(args.reader, '--sound', bad))
            if name == 'aac.aac':
                assert 0 <= len(whole)-len(left) <= 4096 and left[-100000:] == whole[-100000:], (name, turn, value, len(left), len(whole))
                continue
            # Vorbis has no fixed packet length, so WebM's milliseconds are all that is known after a loss.
            slack = 96 if name == 'vorbis.webm' else 2
            assert abs(len(left)-len(whole)) <= slack, (name, turn, value, len(left)//2, len(whole)//2)
            if slack > 2:
                assert left[-100000:] == whole[-100000:], (name, turn, value)
                continue
            wrong = []
            for b in range(0, min(len(left), len(whole)), 4096):
                one, two = left[b:b+4096], whole[b:b+4096]
                if one != two:
                    wrong += [b+k for k, (x, y) in enumerate(zip(one, two)) if abs(x-y) > 1e-3]
            near = 288000*i/len(rows)
            # MP3 frames keep data in earlier ones, an Ogg page holds up to a second, and the filters of all codecs reach into the next packet.
            assert wrong and wrong[0]//2 > near-(60000 if name.endswith('ogg') else 9000) and wrong[-1]//2 < near+(60000 if name.endswith('ogg') else 30000), (name, turn, value, near, wrong[0]//2 if wrong else -1, wrong[-1]//2 if wrong else -1)
            for start in (0, near/48-20, near/48+800):
                seeked = floats(run(args.reader, '--sound', bad, str(int(max(0, start)))))
                rest = whole[2*int(max(0, start))*48:]
                slack = 96 if name.endswith(('mkv', 'webm')) else 2
                assert abs(len(seeked)-len(rest)) <= slack, (name, turn, value, start, len(seeked), len(rest))


def pictures_pid(data, unit):
    pids = [(data[i+1] & 31) << 8 | data[i+2] for i in range(unit-188, len(data)-187, unit)]
    return max(set(pids), key=pids.count)


def transport(args, root):
    for name, (video, audio, options, mux) in TRANSPORT.items():
        path = root/name
        ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=30000/1001', '-f', 'lavfi', '-i', TONE.format(48000), '-t', '6',
               '-pix_fmt', 'yuv420p', '-g', '30', *options, *mux, path)
        streams, duration, packets = listing(args, path)
        assert [s[2] for s in streams] == [video, audio] and streams[0][4] == '322x184' and abs(duration-6) < .06, (name, streams, duration)
        expected = [probed(args, path, stream) for stream in 'va']
        base = min(p[0] for rows in expected for p in rows if p[0] is not None)
        pictures, sounds = ([p for p in packets if p[0] == i] for i in (0, 1))
        assert [(p[1]+base, p[4]) for p in pictures] == [p[:2] for p in expected[0]], name
        whole = run(args.reader, '--video', path)
        reference = ffmpeg(args, '-i', path, '-f', 'rawvideo', 'pipe:1')
        size = 322*184*3//2
        if video == 'mpeg2video':
            assert [p[5:7] for p in pictures] == [p[2:] for p in expected[0]], name
            assert len(whole) == len(reference) and max(abs(a-b) for a, b in zip(whole[:9*size], reference)) < 8, name
        else:
            assert whole == reference, (name, len(whole)//size, len(reference)//size)
        seeks(args, path, '--video', whole, size, (0, .5, 1.02, 2.9, 4.4, 5.9))
        assert len(run(args.reader, '--video', path, '2900')) <= 120*size, name
        # MP3 is stated in 90 kHz ticks, and FFmpeg rounds its own sums.
        header = 7 if audio == 'aac' else 0
        assert [p[5]+header for p in sounds] == [p[2] for p in expected[1]], name
        assert all(abs(p[1]+base-e[0]) <= 1 for p, e in zip(sounds, expected[1])), name
        sound = run(args.reader, '--audio', path)
        assert snr(floats(ffmpeg(args, '-i', path, '-f', 'f32le', 'pipe:1')), floats(sound)) > 40, name
        seeks(args, path, '--audio', sound, 8, (0, .3, 2.2, 5.5), 35)
        data, unit = path.read_bytes(), 192 if name.endswith('m2ts') else 188
        if video == 'mpeg2video' and unit == 188:
            changed, count = unstamped(data)
            bare = root/f'bare-{name}'
            bare.write_bytes(changed)
            assert count > 100 and [p[:2]+p[3:] for p in listing(args, bare)[2] if p[0] == 0] == [p[:2]+p[3:] for p in pictures], (name, count)
        cut = root/f'cut-{name}'
        cut.write_bytes(data[len(data)//3+57:-1000])
        left = [p for p in listing(args, cut)[2] if p[0] == 0]
        known = {p[5:7] for p in pictures}
        assert left[0][4] and len(left) > 80 and all(p[5:7] in known for p in left[1:-1]), (name, len(left))
        assert len(run(args.reader, '--video', cut)) >= (len(left)-1)*size, name
        at = len(data)//2//unit*unit
        damaged = root/f'damaged-{name}'
        damaged.write_bytes(data[:at]+data[at+20*unit+31:])
        left = [p for p in listing(args, damaged)[2] if p[0] == 0]
        assert len(pictures)-45 < len(left) < len(pictures) and left[-1][1:3] == pictures[-1][1:3], (name, len(left), len(pictures))
        assert len(set(left)-set(pictures)) <= 1, (name, set(left)-set(pictures))
        run(args.reader, '--video', damaged)
        # The packet counter repeats after 16, so that it can look intact after a loss.
        pid = pictures_pid(data, unit)
        for n in range(8):
            start = len(data)*(n+1)//10//unit*unit
            stop, lost = start, 0
            while lost < 16:
                lost += pid == (data[stop+unit-187] & 31) << 8 | data[stop+unit-186]
                stop += unit
            damaged.write_bytes(data[:start]+data[stop:stop+unit-31]+data[stop+unit:])
            run(args.reader, '--video', damaged)
            damaged.write_bytes(data[:start]+data[stop:])
            left = run(args.reader, '--video', damaged)
            assert len(whole)-60*size <= len(left) <= len(whole), (name, n, len(left)//size)
            assert n > 5 or left[-25*size:] == whole[-25*size:], (name, n)
            left = run(args.reader, '--video', damaged, str(600*(n+1)))
            assert n > 5 or left[-25*size:] == whole[-25*size:], (name, n)
        joined = root/f'joined-{name}'
        joined.write_bytes(data+data)
        twice = [p for p in listing(args, joined)[2] if p[0] == 0]
        assert len(twice) >= 2*len(pictures)-1, (name, len(twice))
        assert all(0 <= b[2]-a[2] < 45000 for a, b in zip(twice, twice[1:])), name
    several = root/'several.ts'
    ffmpeg(args, '-i', root/'h264.ts', '-i', root/'mpeg2.ts', '-map', '0:v', '-map', '0:a', '-map', '1:a', '-c', 'copy',
           '-metadata:s:a:0', 'language=deu', several)
    text = run(args.reader, '--packets', several).decode().splitlines()
    assert [line.split()[2] for line in text[:3]] == ['h264', 'aac', 'ac3'], text[:3]


def unstamped(data):
    data, count = bytearray(data), 0
    for i in range(0, len(data), 188):
        if not data[i+1] & 64 or (data[i+1] & 31) << 8 | data[i+2] != 256:
            continue
        at = i+4+(1+data[i+4] if data[i+3] & 32 else 0)
        picture = data.find(b'\0\0\1\0', at+9+data[at+8], i+188)
        if data[at+7] & 128 and picture > 0 and data[picture+5] >> 3 & 7 != 1:
            data[at+7] &= 63
            data[at+9:at+9+data[at+8]] = b'\xff'*data[at+8]
            count += 1
    return data, count


def film(data):
    data, shown = bytearray(data), []
    for match in re.finditer(b'\0\0\1\xb3', data):
        data[match.start()+7] = data[match.start()+7] & 0xf0 | 4
    for match in re.finditer(b'\0\0\1\xb5', data):
        i = match.start()+4
        if data[i] >> 4 == 1:
            data[i+1] &= 0xf7
        elif data[i] >> 4 == 8:
            at = data.rfind(b'\0\0\1\0', 0, i)
            place = data[at+4] << 2 | data[at+5] >> 6
            data[i+3] = data[i+3] & 0x7d | (2 if place % 2 == 0 else 0) | (128 if place % 4 < 2 else 0)
    return data


def program(args, root):
    size = 322*184*3//2
    source = ['-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=30000/1001', '-f', 'lavfi', '-i', TONE.format(48000), '-t', '4',
              '-pix_fmt', 'yuv420p', '-c:v', 'mpeg2video', '-bf', '2', '-g', '12']
    for name, options in (('mp2.mpg', ['-c:a', 'mp2']), ('ac3.vob', ['-c:a', 'ac3']), ('video.m2v', ['-an'])):
        path = root/name
        ffmpeg(args, *source, *options, path)
        streams, duration, found = listing(args, path)
        raw = name.endswith('m2v')
        assert [s[2] for s in streams] == ['mpeg2video', name[:3]][:1 if raw else 2], (name, streams)
        assert streams[0][3] == ('1001/60000' if raw else '1/90000') and (raw or abs(duration-4) < .06), (name, streams, duration)
        packets, sounds = ([p for p in found if p[0] == i] for i in (0, 1))
        expected = probed(args, path, 'v')
        assert [p[4:7] for p in packets] == [p[1:] for p in expected], name
        start = 0
        if not raw:
            shifts = {e[0]-p[1] for p, e in zip(packets, expected) if e[0] is not None}
            assert max(shifts)-min(shifts) <= 1, (name, shifts)
            heard = probed(args, path, 'a')
            assert [p[5:7] for p in sounds] == [p[2:] for p in heard], name
            start = min(p[1] for p in packets)
            assert min(start, sounds[0][1]) == 0, name
            assert all(abs(e[0]-p[1]-min(shifts)) <= 1 for p, e in zip(sounds, heard) if e[0] is not None), name
            sound = run(args.reader, '--audio', path)
            assert snr(floats(ffmpeg(args, '-i', path, '-map', '0:a', '-f', 'f32le', 'pipe:1')), floats(sound)) > 40, name
            seeks(args, path, '--audio', sound, 8, (0, .3, 2.2, 3.7), 35)
        step = 2 if raw else 3003
        assert sorted(p[1] for p in packets) == [start+i*step for i in range(120)], name
        whole = run(args.reader, '--video', path)
        reference = ffmpeg(args, '-i', path, '-map', '0:v', '-fps_mode', 'passthrough', '-f', 'rawvideo', 'pipe:1')
        assert len(whole) == len(reference) and max(abs(a-b) for a, b in zip(whole[:9*size], reference)) < 8, name
        seeks(args, path, '--video', whole, size, (0, .5, 1.3, 2.9, 3.9))
        assert len(run(args.reader, '--video', path, '2900')) <= 48*size, name
    path = root/'damaged.mpg'
    data = (root/'mp2.mpg').read_bytes()
    at = len(data)//2
    path.write_bytes(data[:at]+data[at+5000:])
    known, left = set(listing(args, root/'mp2.mpg')[2]), listing(args, path)[2]
    assert len(known)-26 < len(left) < len(known) and len(set(left)-known) <= 2 and left[-1] in known, (len(left), set(left)-known)
    path = root/'film.m2v'
    ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=24000/1001', '-frames:v', '96', '-c:v', 'mpeg2video', '-bf', '2', '-g', '12', path)
    path.write_bytes(film(path.read_bytes()))
    packets = sorted(p[1:4:2] for p in listing(args, path)[2])
    assert packets == [(i//2*5+i % 2*3, 2 if i % 2 else 3) for i in range(96)], packets[:8]


def mpeg_audio(args, root):
    for name, rate, options in (('info', 44100, []), ('plain', 48000, ['-write_xing', '0']), ('low', 22050, ['-q:a', '5', '-id3v2_version', '3', '-metadata', 'title=Tone'])):
        path = root/f'{name}.mp3'
        ffmpeg(args, '-f', 'lavfi', '-i', TONE.format(rate)+':d=3.1', '-c:a', 'libmp3lame', *options, path)
        streams, duration, packets = listing(args, path)
        expected = probed(args, path, 'a')
        assert [p[5:7] for p in packets] == [p[2:] for p in expected], name
        whole = run(args.reader, '--audio', path)
        reference = ffmpeg(args, '-i', path, '-f', 'f32le', 'pipe:1')
        assert len(whole) == len(reference) and snr(floats(reference), floats(whole)) > 60, (name, len(whole), len(reference))
        assert abs(duration-len(whole)/8/rate) < 1e-5, (name, duration, len(whole)/8/rate)
        seeks(args, path, '--audio', whole, 8, (0, .02, 1.1, 2.9), 35)


def elementary(args, root):
    kinds = dict(PLAYED, baseline=['-c:v', 'libx264', '-profile:v', 'baseline', '-g', '20'],
                 interlaced=['-c:v', 'libx264', '-flags', '+ildct+ilme', '-bf', '2', '-g', '20'],
                 slices=['-c:v', 'libx264', '-g', '20', '-slices', '4', '-x264-params', 'aud=1'])
    del kinds['vp9']
    size = 322*184*3//2
    for name, options in kinds.items():
        movie, path = root/f'raw-{name}.mp4', root/f'raw-{name}.bin'
        ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=24000/1001', '-frames:v', '90', '-pix_fmt', 'yuv420p', *options, movie)
        ffmpeg(args, '-i', movie, '-c', 'copy', '-f', 'hevc' if 'hevc' in name else 'h264', path)
        streams, _, packets = listing(args, path)
        assert streams[0][2:5] == ['hevc' if 'hevc' in name else 'h264', '1001/24000', '322x184'], (name, streams)
        times = [p[0] for p in probed(args, movie, 'v')]
        rank = {pts: i for i, pts in enumerate(sorted(times))}
        assert [p[1] for p in packets] == [rank[pts] for pts in times], (name, [p[1] for p in packets][:30])
        if name != 'interlaced':
            whole = run(args.reader, '--video', path)
            scale = 2 if '10' in name else 1
            pixels = 'yuv420p10le' if scale == 2 else 'yuv420p'
            assert whole == ffmpeg(args, '-i', movie, '-f', 'rawvideo', '-pix_fmt', pixels, 'pipe:1'), name
            seeks(args, path, '--video', whole, size*scale, (0, .5, 1.2, 2.4, 3.7))
            assert len(run(args.reader, '--video', path, '3700')) <= 25*size*scale, name
        for at in (0, 700, 1700, 3700):
            part = listing(args, path, at)[2]
            assert part[0][4] and part[0][1] <= at*24/1001 and set(part) <= set(packets) and part[-1] == packets[-1], (name, at, part[0])
        data = path.read_bytes()
        joined = root/f'raw-{name}-joined.bin'
        joined.write_bytes(data+data)
        assert [p[1] for p in listing(args, joined)[2]] == [p[1]+n for n in (0, 90) for p in packets], name
        cut = root/f'raw-{name}-cut.bin'
        cut.write_bytes(data[:-20])
        assert [p[1:5] for p in listing(args, cut)[2]] == [p[1:5] for p in packets], name


MOVIES = {
    'avc.mp4': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'aac'],
    'hevc.mp4': ['-c:v', 'libx265', '-x265-params', 'log-level=none', '-c:a', 'libopus'],
    'av1.mp4': ['-c:v', 'libsvtav1', '-c:a', 'libmp3lame'],
    'vp9.webm': ['-c:v', 'libvpx-vp9', '-b:v', '300k', '-c:a', 'libopus'],
    'vp8.webm': ['-c:v', 'libvpx', '-b:v', '300k', '-c:a', 'vorbis', '-strict', '-2'],
    'mpeg2.mkv': ['-c:v', 'mpeg2video', '-bf', '2', '-c:a', 'pcm_s24le'],
    'flac.mkv': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'flac'],
    'ac3.mkv': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'ac3'],
    'eac3.mp4': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'eac3'],
    'alac.mp4': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'alac'],
    'part.mp4': ['-c:v', 'libx264', '-bf', '3', '-c:a', 'aac', '-movflags', 'frag_keyframe+empty_moov+delay_moov'],
}


def movie(args, root, name):
    path = root/name
    ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=322x184:rate=30000/1001', '-f', 'lavfi', '-i', TONE.format(48000), '-t', '4', '-ac', '2',
           '-pix_fmt', 'yuv420p', '-g', '30', *MOVIES[name], path)
    return path


def movies(args, root):
    files = [movie(args, root, name) for name in MOVIES]
    for source in ('avc.mp4', 'hevc.mp4', 'av1.mp4'):
        files.append(root/source.replace('.mp4', '-copy.mkv'))
        ffmpeg(args, '-i', root/source, '-c', 'copy', files[-1])
    for path in files:
        streams, duration, packets = listing(args, path)
        assert abs(duration-4) < .06 and streams[0][4] == '322x184', (path.name, duration, streams)
        for i, kind in enumerate('va'):
            num, den = map(int, streams[i][3].split('/'))
            found = [p for p in packets if p[0] == i]
            expected = probed(args, path, kind)
            base = run(args.ffprobe, '-v', 'error', '-select_streams', kind, '-show_entries', 'stream=time_base', '-of', 'csv=p=0', path).decode()
            a, b = map(int, base.strip().strip(',').split('/'))
            assert [p[5:7] for p in found] == [p[2:] for p in expected], (path.name, kind)
            assert kind == 'a' or [p[4] for p in found] == [p[1] for p in expected], path.name
            # Matroska rounds to milliseconds, and audio is counted exactly here.
            worst = max(abs(p[1]*num/den-e[0]*a/b) for p, e in zip(found, expected))
            assert worst < (1e-9 if path.suffix == '.mp4' else .0021), (path.name, kind, worst)
        for at in (0, 700, 2100, 3900):
            part = listing(args, path, at)[2]
            num, den = map(int, streams[0][3].split('/'))
            first = next(p for p in part if p[0] == 0)
            keys = [p for p in packets if p[0] == 0 and p[4] and p[1]*num/den <= at/1000]
            assert first[4] and (not keys or first[1] <= keys[-1][1]) and part[-1][5:7] == packets[-1][5:7], (path.name, at, first)
            assert {p[5:7] for p in part} <= {p[5:7] for p in packets}, (path.name, at)


WRITERS = {
    'matroska': ('mkv', {'h264', 'hevc', 'av1', 'vp8', 'vp9', 'mpeg2video', 'aac', 'mp3', 'opus', 'vorbis', 'pcm', 'flac', 'alac', 'mp2', 'ac3', 'eac3'}, .0021),
    'webm': ('webm', {'av1', 'vp8', 'vp9', 'opus', 'vorbis'}, .0021),
    'mp4': ('mp4', {'h264', 'hevc', 'av1', 'vp9', 'aac', 'mp3', 'opus', 'flac', 'alac', 'mp2', 'ac3', 'eac3'}, .0011),
    'fragmented': ('frag.mp4', {'h264', 'hevc', 'av1', 'vp9', 'aac', 'mp3', 'opus', 'flac', 'alac', 'mp2', 'ac3', 'eac3'}, .0011),
    'mpegts': ('ts', {'h264', 'hevc', 'mpeg2video', 'aac', 'mp3', 'mp2', 'ac3', 'eac3'}, .0031),
    'ogg': ('ogg', {'opus', 'vorbis', 'flac'}, .0031),
}


def remux(args, *options):
    return run(args.remux, *options)


def tracks(listing):
    streams, _, packets = listing
    base = [tuple(map(int, s[3].split('/'))) for s in streams]
    return [(s[2], [(p[1]*base[i][0]/base[i][1], p[4], p[5], p[6], p[7]) for p in packets if p[0] == i]) for i, s in enumerate(streams)]


def writer(args, root, name):
    suffix, codecs, tolerance = WRITERS[name]
    root = root/f'write-{name}'
    root.mkdir()
    sources = [movie(args, root, source) for source in MOVIES]
    for source, options in (('avc.mp4', []), ('mpeg2.mkv', ['-an'])):
        sources.append(root/(source.split('.')[0]+'.ts'))
        ffmpeg(args, '-i', root/source, '-c', 'copy', *options, sources[-1])
    for made, source, options in (('raw.h264', 'avc.mp4', ['-an']), ('program.mpg', 'mpeg2.mkv', ['-c:a', 'mp2']), ('raw.m2v', 'mpeg2.mkv', ['-an']), ('sound.mp3', 'av1.mp4', ['-vn'])):
        sources.append(root/made)
        ffmpeg(args, '-i', root/source, '-c', 'copy', *options, sources[-1])
    for source in sources:
        before = listing(args, source)
        named = [codec if codec != 'unknown' else 'other' for codec, _ in tracks(before)]
        kept = [i for i, codec in enumerate(named) if codec in codecs]
        path = root/f'{source.name}.{suffix}'
        if len(kept) < len(named):
            result = subprocess.run([args.remux, name, source, path], capture_output=True, timeout=60)
            assert result.returncode == UNSUPPORTED and path.stat().st_size == 0, (name, source.name, result.returncode)
            if not kept:
                continue
        remux(args, name, source, path, '--skip', '--force')
        after = listing(args, path)
        old, new = [tracks(before)[i] for i in kept], tracks(after)
        assert [c for c, _ in old] == [c for c, _ in new], (name, source.name)
        shifts = []
        for (codec, a), (_, b) in zip(old, new):
            assert [p[1] for p in a] == [p[1] for p in b], (name, source.name, codec, len(a), len(b))
            repeats = name == 'mpegts' and codec in ('h264', 'hevc')
            assert all(p[2:4] == q[2:4] or repeats and p[1] and q[2] >= p[2] for p, q in zip(a, b)), (name, source.name, codec)
            # The first Vorbis packet has no sound, and containers date it differently.
            silent = 1 if codec == 'vorbis' else 0
            shifts += [q[0]-p[0] for p, q in zip(a[silent:], b[silent:])]
            # Transport streams cannot trim the end of the sound.
            assert name == 'mpegts' or abs(a[-1][4]-b[-1][4]) < 30000, (name, source.name, codec, a[-1], b[-1])
        assert max(shifts)-min(shifts) < tolerance, (name, source.name, min(shifts), max(shifts))
        assert abs(after[1]-before[1]) < .08 or not before[1], (name, source.name, before[1], after[1])
        report = subprocess.run([args.ffprobe, '-v', 'warning', '-show_packets', path], capture_output=True, timeout=60)
        warnings = [line for line in report.stderr.decode().splitlines() if 'Guessed Channel' not in line]
        assert report.returncode == 0 and not warnings, (name, source.name, warnings)
        for i, (codec, _) in enumerate(old):
            kind = 'audio' if codec in ('aac', 'mp3', 'opus', 'vorbis', 'pcm', 'flac', 'alac', 'mp2', 'ac3', 'eac3') else 'video'
            if codec == 'unknown':
                continue
            if kind == 'video':
                pictures = [ffmpeg(args, '-i', f, '-map', '0:v', '-fps_mode', 'passthrough', '-f', 'rawvideo', 'pipe:1') for f in (source, path)]
                assert pictures[0] == pictures[1] and pictures[0], (name, source.name)
            whole = run(args.reader, f'--{kind}', path)
            expected = run(args.reader, f'--{kind}', source)
            if name == 'mpegts' and kind == 'audio':
                # The encoder's delay is not marked either, so it is heard.
                at = whole.find(expected)
                assert expected and 0 <= at <= 8*4096 and at % 8 == 0, (name, source.name, at, len(whole), len(expected))
            elif name == 'ogg':
                # A start rounded to milliseconds can hide a few samples in the source.
                assert whole.endswith(expected) and len(whole)-len(expected) < 8*48, (name, source.name, len(whole), len(expected))
            else:
                assert whole == expected, (name, source.name, kind)
            floor = {'video': None, 'audio': 18}[kind]
            seeks(args, path, f'--{kind}', whole, 8, (0, 1.3, 3.4), floor)
        if name in ('matroska', 'webm', 'fragmented', 'mpegts', 'ogg'):
            piped = root/f'piped-{source.name}.{suffix}'
            piped.write_bytes(remux(args, name, source, '-', '--skip'))
            assert tracks(listing(args, piped)) == new, (name, source.name)
        else:
            result = subprocess.run([args.remux, name, source, '-', '--skip'], capture_output=True, timeout=60)
            assert result.returncode == UNSUPPORTED and not result.stdout, (name, source.name, result.returncode)
    result = subprocess.run([args.remux, name, source, path, '--skip'], capture_output=True, timeout=60)
    assert result.returncode == errno.EEXIST, result


# Decoders run on worker threads with small stacks in the player, so a format
# that passes in a probe can still fail here.
PLAYER = {
    'h264-aac.mkv': ['-c:v', 'libx264', '-c:a', 'aac'],
    'hevc-mp3.mkv': ['-c:v', 'libx265', '-x265-params', 'log-level=none', '-c:a', 'libmp3lame'],
    'vp9-opus.mp4': ['-c:v', 'libvpx-vp9', '-c:a', 'libopus'],
    'h264-mp3.mp4': ['-c:v', 'libx264', '-c:a', 'libmp3lame'],
    'vp8.ivf': ['-c:v', 'libvpx', '-an'],
    'vp9.ivf': ['-c:v', 'libvpx-vp9', '-an'],
    'av1.obu': ['-c:v', 'libsvtav1', '-an'],
    'aac.aac': ['-c:a', 'aac', '-vn'],
    'opus.ogg': ['-c:a', 'libopus', '-vn'],
    'vorbis.ogg': ['-c:a', 'vorbis', '-strict', '-2', '-ac', '2', '-vn'],
    'h264-aac.ts': ['-c:v', 'libx264', '-c:a', 'aac'],
    'hevc-mp3.ts': ['-c:v', 'libx265', '-x265-params', 'log-level=none', '-c:a', 'libmp3lame'],
    'mpeg2-aac.ts': ['-c:v', 'mpeg2video', '-c:a', 'aac'],
    'raw.h264': ['-c:v', 'libx264', '-an'],
    'raw.hevc': ['-c:v', 'libx265', '-x265-params', 'log-level=none', '-an'],
    'pcm.wav': ['-c:a', 'pcm_s24le', '-vn'],
    'mpeg2-mp2.mpg': ['-c:v', 'mpeg2video', '-c:a', 'mp2'],
    'mpeg2-ac3.vob': ['-c:v', 'mpeg2video', '-c:a', 'ac3'],
    'h264-eac3.mp4': ['-c:v', 'libx264', '-c:a', 'eac3'],
    'h264-alac.mkv': ['-c:v', 'libx264', '-c:a', 'alac'],
    'flac.flac': ['-c:a', 'flac', '-vn'],
    'ac3.ac3': ['-c:a', 'ac3', '-vn'],
}


def player(args, root, name):
    path = root/name
    options = PLAYER[name]
    ffmpeg(args, '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=25:duration=1', '-f', 'lavfi', '-i', 'sine=r=48000:d=1',
           '-pix_fmt', 'yuv420p', *options, path)
    native = [args.player, '--media-engine', 'native']
    tracks = run(*native, '--list-tracks', path).decode()
    assert ('video codec' in tracks, 'audio codec' in tracks) == ('-vn' not in options, '-an' not in options), tracks
    count = int(run(*native, '--probe', path).split()[-1])
    assert count == 25 if '-vn' not in options else 47900 <= count <= 50176, (name, count)
    env = dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE='320x180', BULGAWATCH_TEST_NO_SUBTITLES='1', BULGAWATCH_TEST_DIAGNOSTICS='basic')
    # The fake window closes soon after the last picture, before a sound file ends.
    mode = ['--audio-only'] if '-vn' in options else []
    result = subprocess.run([*native, *mode, '--stats', path], env=env, capture_output=True, timeout=30)
    log = (result.stdout+result.stderr).decode()
    assert result.returncode == 0 and 'audio_error=0' in log, (name, result.returncode, log[-800:])
    if '-vn' not in options:
        assert 'decoded=25' in log and 'video_ended=true' in log, (name, log[-800:])
    if '-an' not in options:
        assert 'section=audio state=ended' in log, (name, log[-800:])


def vvc(args, root):
    source = ROOT/'tests/fixtures/main10.266'
    streams, _, packets = listing(args, source)
    assert streams[0][2:5] == ['vvc', '1/25', '128x72'], streams
    order = [15, 7, 3, 1, 0, 2, 5, 4, 6, 11, 9, 8, 10, 13, 12, 14, 23, 19, 17, 16, 18, 21, 20, 22, 27, 25, 24, 26, 29, 28]
    assert [p[1] for p in packets] == order and [p[1] for p in packets if p[4]] == [15], packets
    payload = [p[5:7] for p in packets]
    shown = ffmpeg(args, '-i', source, '-f', 'rawvideo', 'pipe:1')
    assert len(shown) == 30*128*72*3
    record = bytes(map(int, run(args.bits, '--vvc', source).decode().splitlines()[1:-1]))
    if not args.remux:
        return
    movie = root/'vvc-ffmpeg.mp4'
    ffmpeg(args, '-i', source, '-c', 'copy', movie)
    expected = box(movie.read_bytes(), b'vvcC')[4:]
    # Two bits after the sublayer count hint at a constant frame rate. FFmpeg keeps padding after the last set.
    masked = bytes([expected[0], expected[1], expected[2] & 0xf3])+expected[3:]
    assert record[:3] == masked[:3] and sets_of(record) == sets_of(masked), (record.hex(), masked.hex())
    paths = {'raw': source}
    for name, suffix in (('mp4', 'mp4'), ('fragmented', 'frag.mp4'), ('matroska', 'mkv'), ('mpegts', 'ts')):
        for start in list(paths) if name == 'mp4' else ['raw']:
            path = root/f'vvc-{start}.{suffix}'
            run(args.remux, name, paths[start], path)
            told, _, copied = listing(args, path)
            assert told[0][2] == 'vvc' and told[0][4] == '128x72', (path.name, told)
            first = min(p[1] for p in copied)
            num, den = map(int, told[0][3].split('/'))
            assert [round((p[1]-first)*num*25/den) for p in copied] == order, (path.name, [p[1] for p in copied])
            if name != 'mpegts':
                assert [p[5:7] for p in copied] == payload and [p[4] for p in copied] == [p[4] for p in packets], path.name
            assert ffmpeg(args, '-i', path, '-fps_mode', 'passthrough', '-f', 'rawvideo', 'pipe:1') == shown, path.name
            paths[name] = path
    back = root/'vvc-back.mp4'
    run(args.remux, 'mp4', paths['mpegts'], back)
    assert ffmpeg(args, '-i', back, '-fps_mode', 'passthrough', '-f', 'rawvideo', 'pipe:1') == shown
    data = source.read_bytes()
    for i in range(40):
        bad = bytearray(data[:len(data)-i*31])
        bad[(i*97) % len(bad)] ^= 1 << (i % 8)
        path = root/'vvc-bad.266'
        path.write_bytes(bad)
        status = subprocess.run([args.reader, '--packets', path], capture_output=True, timeout=30).returncode
        assert 0 <= status < 128, (i, status)


def sets_of(record):
    at = 4+1+2+record[4]
    layers = record[2] >> 4 & 7
    if layers > 1:
        present = bin(record[at] >> (9-layers)).count('1')
        at += 1+present
    at += 1+4*record[at]+6
    found = []
    count, at = record[at], at+1
    for _ in range(count):
        kind, number = struct.unpack_from('>BH', record, at)
        at += 3
        for _ in range(number):
            size, = struct.unpack_from('>H', record, at)
            found.append((kind & 31, record[at+2:at+2+size].rstrip(b'\0')))
            at += 2+size
    assert at == len(record)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True, type=Path)
    for tool in ('ffprobe', 'bits', 'video', 'audio', 'reader', 'remux', 'player'):
        parser.add_argument('--'+tool, type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--only', default='', help='run only the checks whose names start with this')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='bulga-containers-') as directory:
        root = Path(directory)
        checks = {}
        if args.reader:
            checks |= {f'bits-{name}': lambda name=name: configuration(args, root, name) for name in VIDEO}
            checks |= {'bits-units': lambda: run(args.bits), 'bits-vpx': lambda: vpx_configuration(args, root)}
            checks |= {f'video-{name}': lambda name=name: video_playback(args, root, name) for name in PLAYED}
            checks |= {f'damage-{name}': lambda name=name: damage(args, root, name) for name in DAMAGED}
            checks |= {f'sound-{name}': lambda name=name: sound_damage(args, root, name) for name in LOST_SOUND}
            checks |= {f'gaps-{name}': lambda name=name: gaps(args, root, name) for name in [*DAMAGED, *LOST_SOUND] if name.endswith(('mkv', 'webm')) and name != 'mjpeg.mkv'}
            checks |= {f'audio-{name}': lambda name=name: audio_playback(args, root, name) for name in SOUND}
            checks |= {f'read-{check.__name__}': lambda check=check: check(args, root) for check in (adts, wav, frames, ogg, transport, program, mpeg_audio, elementary, movies, vvc)}
        if args.remux:
            checks |= {f'write-{name}': lambda name=name: writer(args, root, name) for name in WRITERS}
        if args.player:
            checks |= {f'player-{name}': lambda name=name: player(args, root, name) for name in PLAYER}
        checks = {name: check for name, check in checks.items() if name.startswith(args.only)}
        with ThreadPoolExecutor(args.jobs) as pool:
            done = {name: pool.submit(check) for name, check in checks.items()}
            failures = {name: error for name, result in done.items() if (error := result.exception())}
        for name, error in failures.items():
            print('FAIL', name, *traceback.format_exception(error)[-3:])
        if failures:
            raise SystemExit(1)
        print(f'{len(checks)} container checks passed')


if __name__ == '__main__':
    main()
