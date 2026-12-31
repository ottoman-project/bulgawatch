#!/usr/bin/env python3
"""Compare native Matroska packets and metadata to an independently muxed file."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib

from test_vp8 import element


def run(*cmd):
    result = subprocess.run(cmd, capture_output=True, timeout=60)
    if result.returncode:
        raise AssertionError(f'{cmd} exited with {result.returncode}\n{result.stderr.decode(errors="replace")}')
    return result.stdout


def report(probe, path, *opts):
    return run(probe, *opts, path).decode().splitlines()


def packets(lines):
    return [line.split()[1:] for line in lines if line.startswith('packet ')]


def muxed(args, root):
    subtitle = root/'captions.srt'
    subtitle.write_text('1\n00:00:00,125 --> 00:00:00,750\nA Matroska subtitle\n')
    meta = root/'chapters.ffmeta'
    meta.write_text(';FFMETADATA1\nTITLE=Segment title\nCOMMENT=container tag\n[CHAPTER]\n'
                    'TIMEBASE=1/1000\nSTART=125\nEND=750\ntitle=First chapter\n')
    attached = root/'notes.txt'
    attached.write_bytes(b'A file stored in Matroska.\n' * 2500)
    movie = root/'streams.bin'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=s=64x48:r=8:d=1',
        '-f', 'lavfi', '-i', 'sine=r=44100:d=1', '-i', subtitle, '-f', 'ffmetadata', '-i', meta,
        '-map', '0:v', '-map', '1:a', '-map', '1:a', '-map', '2:s', '-map_metadata', '3', '-map_chapters', '3',
        '-c:v', 'libx264', '-g', '4', '-c:a:0', 'aac', '-c:a:1', 'libmp3lame', '-c:s', 'srt',
        '-metadata:s:a:1', 'language=fra', '-metadata:s:a:1', 'title=Second audio',
        '-disposition:s:0', 'forced', '-attach', attached, '-metadata:s:t', 'mimetype=text/plain',
        '-cluster_time_limit', '200', '-f', 'matroska', movie)
    expected = json.loads(run(args.ffprobe, '-v', 'error', '-show_packets', '-show_streams', '-show_chapters',
                              '-show_data_hash', 'CRC32', '-of', 'json', movie))
    lines = report(args.probe, movie)
    text = '\n'.join(lines)
    for value in ('demuxer=native-matroska', 'codec_id=V_MPEG4/ISO/AVC', 'codec_id=A_AAC',
                  'codec_id=A_MPEG/L3', 'codec_id=S_TEXT/UTF8', 'subtitle codec=subrip',
                  'forced=true', 'language=fra title=Second audio', 'name=notes.txt type=text/plain',
                  f'attachment_crc {zlib.crc32(attached.read_bytes())}', 'tag COMMENT=container tag'):
        assert value in text, (value, text[:3000])
    chapter = expected['chapters'][0]
    assert f"chapter {chapter['id']} 125000000 750000000" in lines
    oracle = {}
    for stream in expected['streams']:
        if stream['codec_type'] == 'attachment':
            continue
        i = stream['index']
        if 'extradata_hash' in stream:
            assert f"private {i} {int(stream['extradata_hash'].split(':')[1], 16)}" in lines
        assert stream['time_base'] == '1/1000'
        oracle[i] = [p for p in expected['packets'] if p['stream_index'] == i]
    multiplexed = [list(map(int, line.split()[1:])) for line in lines if line.startswith('mux ')]
    assert [int(v) for v in next(l for l in lines if l.startswith("rewind ")).split()[1:]] == multiplexed[0]
    assert [r[2] for r in multiplexed] == sorted(r[2] for r in multiplexed)
    assert [(r[0], r[3]) for r in multiplexed] == [
        (p['stream_index'], int(p['data_hash'].split(':')[1],16)) for p in expected['packets']]
    rows = packets(lines)
    assert len(rows) == sum(map(len, oracle.values()))
    for i, reference in oracle.items():
        actual = [r for r in rows if int(r[0]) == i]
        assert len(actual) == len(reference)
        for row, pkt in zip(actual, reference):
            # ffprobe rounds the nanosecond CodecDelay to its millisecond time base.
            assert abs(int(row[1])-pkt['pts']*1000000) <= 500000, (row,pkt)
            assert (row[3] == 'true', int(row[4]), int(row[5])) == (
                'K' in pkt['flags'], int(pkt['size']), int(pkt['data_hash'].split(':')[1], 16)), (row,pkt)
            if i == 3:
                assert int(row[2]) == pkt['duration']*1000000
    restarted = packets(report(args.probe, movie, '--seek'))
    for i in oracle:
        suffix = [p for p in restarted if int(p[0]) == i]
        full = [p for p in rows if int(p[0]) == i]
        assert suffix and suffix == full[-len(suffix):]


def synthetic(args, root):
    path = root/'late.webm'
    header = element(0x1a45dfa3, element(0x4282, b'matroska\x00'))
    uid = (1 << 64)-3
    track = (element(0xd7, 9)+element(0x73c5, uid)+element(0x83, 33)+element(0x86, b'M_FUTURE/CUSTOM')+
             element(0x63a2, b'private')+element(0x56aa, 100)+element(0x23314f, struct.pack('>d', 1.5))+
             element(0x22b59d, b'zh-Hant')+element(0x22b59c, b'eng'))
    tracks = element(0x1654ae6b, element(0xae, track))
    def block(delta, flags, data):
        return bytes([0x89])+struct.pack('>hB', delta, flags)+data
    first = element(0xa3, block(-2, 0x84, b'\x01aabb'))
    additions = element(0xa6, element(0xee, 1) + element(0xa5, b'additional frame data'))
    group = element(0xa0, element(0xa1, block(0, 0, b'xyz'))+element(0xfb, b'\xff')+
                    element(0x9b, 2)+element(0x75a2, b'\xff')+element(0xa4, b'state')+
                    element(0x75a1, additions))
    cluster = bytes.fromhex('1f43b675ff')+element(0xe7, 10)+first+group
    info = element(0x1549a966, element(0x2ad7b1, 1000000))
    path.write_bytes(header+element(0x18538067, cluster+tracks+info))
    lines = report(args.probe, path)
    assert any(f'codec_id=M_FUTURE/CUSTOM uid={uid}' in l for l in lines)
    assert any('language=zh-Hant' in l for l in lines)
    assert f"codec_state {zlib.crc32(b'state')}" in lines
    assert f'block_additions {zlib.crc32(additions)}' in lines
    assert all(line.split()[2] == "9" for line in lines if line.startswith("mux "))
    rows = packets(lines)
    assert [(r[1],r[2],r[3],r[6],r[7],r[8]) for r in rows] == [
        ('6999900','0','true','true','0','0'), ('6999900','0','true','false','1','0'),
        ('9999900','3000000','false','true','0','-1')]
    assert [int(r[5]) for r in rows] == [zlib.crc32(b) for b in (b'aa',b'bb',b'xyz')]
    for invalid in (element(0x1a45dfa3, element(0x4282,b'other')),
                    element(0x1a45dfa3, element(0x4282,b'matroska')+element(0x4285,5)),
                    header+element(0x18538067, tracks+tracks+info), path.read_bytes()[:-1]):
        path.write_bytes(invalid)
        assert subprocess.run([args.probe,path],capture_output=True,timeout=5).returncode == 1


def header_stripping(args, root):
    path = root/'stripped.mka'
    header = element(0x1a45dfa3, element(0x4282, b'matroska'))
    info = element(0x1549a966, element(0x2ad7b1, 1000000))
    opus_head = b'OpusHead' + struct.pack('<BBHIhB', 1, 1, 0, 48000, 0, 0)
    audio = element(0xb5, struct.pack('>d', 48000)) + element(0x9f, 1)
    track = (element(0xd7, 1) + element(0x73c5, 1) + element(0x83, 2) +
             element(0x86, b'A_OPUS') + element(0x63a2, opus_head) + element(0xe1, audio))
    method = element(0x4254, 3) + element(0x4255, b'\xf8')
    encodings = element(0x6240, element(0x5034, method))
    for encoded in (False, True):
        stored = b'\xff\xfe' if encoded else b'\xf8\xff\xfe'
        block = element(0xa3, b'\x81\x00\x00\x80' + stored)
        cluster = element(0x1f43b675, element(0xe7, 0) + block)
        entry = track + (element(0x6d80, encodings) if encoded else b'')
        tracks = element(0x1654ae6b, element(0xae, entry))
        path.write_bytes(header + element(0x18538067, info + tracks + cluster))
        lines = report(args.probe, path)
        selectable = any('selectable with --aid' in line for line in lines)
        assert selectable == (not encoded)
        assert (f'encodings 0 {zlib.crc32(encodings)}' in lines) == encoded
        assert [int(row[5]) for row in packets(lines)] == [zlib.crc32(stored)]


def playback(args, root):
    native = [args.player, '--media-engine', 'native']
    audio = root/'audio.mka'
    run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'sine=r=48000:d=0.12', '-c:a', 'libopus', audio)
    assert b'selectable with --aid' in run(*native, '--list-tracks', audio)
    assert b'Audio playback complete' in run(*native, '--audio-only', audio)
    for encoder in ('libvpx', 'libvpx-vp9'):
        path = root/(encoder+'.mkv')
        run(args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=s=160x90:r=12:d=0.5',
            '-f', 'lavfi', '-i', 'sine=r=48000:d=0.5', '-c:v', encoder, '-c:a', 'libopus', path)
        assert b'demuxer=native-matroska' in run(*native, '--list-tracks', path)
        assert int(run(*native, '--probe', path)) == 6
        assert b'Audio playback complete' in run(*native, '--audio-only', '--aid', '1', path)
        env = dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE='160x90',
                   BULGAWATCH_TEST_NO_SUBTITLES='1', BULGAWATCH_TEST_DIAGNOSTICS='basic')
        result = subprocess.run([*native, '--stats', path], env=env, capture_output=True, timeout=30)
        stats = result.stderr.decode()
        assert result.returncode == 0, stats
        assert 'decoded=6' in stats and 'video_ended=true' in stats, stats
        assert 'section=audio state=ended' in stats and 'audio_error=0' in stats, stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg',required=True)
    parser.add_argument('--ffprobe')
    parser.add_argument('--probe')
    parser.add_argument('--player')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        if args.probe:
            muxed(args, Path(tmp))
            synthetic(args, Path(tmp))
            header_stripping(args, Path(tmp))
        if args.player:
            playback(args, Path(tmp))


if __name__ == '__main__':
    main()
