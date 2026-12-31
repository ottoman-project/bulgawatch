#!/usr/bin/env python3
"""Differential MPEG-2 reconstruction, indexing, system stream and player tests."""
import argparse
import hashlib
import math
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import tempfile

from probe_status import INVALID_INPUT, TOO_LARGE, UNSUPPORTED
from test_vp8 import element


def run(*cmd):
    return subprocess.run(cmd, check=True, stdout=subprocess.PIPE, timeout=60).stdout


def encode(args, path, mux, audio=None, size="176x114", source="testsrc2", rate="25", options=()):
    sound = ["-f", "lavfi", "-i", "sine=r=48000:d=0.6", "-c:a", audio] if audio else []
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"{source}=s={size}:r={rate}:d=0.6",
        *sound, "-c:v", "mpeg2video", "-bf", "2", "-g", "6", "-q:v", "3", "-aspect", "16:9",
        *options, "-f", mux, path)


def timing(decoder, path):
    return [list(map(int, row.split())) for row in run(decoder, "--timestamps", path).splitlines()]


def compare(args, path, frames, seek=False):
    times = timing(args.decoder, path)
    assert len(times) == frames, (path, len(times))
    actual = run(args.decoder, path)
    reference = run(args.ffmpeg, "-v", "error", "-threads", "1", "-flags", "+bitexact", "-idct", "simple",
                    "-i", path, "-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-f", "rawvideo", "-")
    assert len(actual) == len(reference), (path, len(actual), len(reference))
    start = times[0][0]
    assert start == 0 or path.suffix in (".mpg", ".vob") and 0 < start < 40000000, (path, start)
    pos = 0
    peak = 0
    worst = 0
    for frame, (pts, duration, w, h, _, _) in enumerate(times):
        if seek:
            assert abs(pts-start-frame*40000000) <= 1 and duration == 40000000, (path, frame, times)
        chroma = ((w+1)//2)*((h+1)//2)
        for plane, size in enumerate((w*h, chroma, chroma)):
            stop = pos+size
            diff = [abs(x-y) for x, y in zip(actual[pos:stop], reference[pos:stop])]
            peak = max(peak, max(diff))
            worst = max(worst, math.sqrt(sum(d*d for d in diff)/size))
            assert peak <= 8 and worst <= 1, (path, frame, plane, peak, worst)
            pos = stop
    assert pos == len(actual)
    if seek:
        for ms in (121, 240, 359, 480, 600):
            first = sum(row[0] < ms*1000000 for row in times)
            expected = actual[first*(pos//frames):]
            for flag in ("--seek-ms", "--warm-seek-ms"):
                assert run(args.decoder, flag, str(ms), path) == expected, (path, ms, flag)
    print(f"{path.name}: {frames} pictures, peak {peak}, worst plane RMS {worst:.4f}")
    return actual


def reject(decoder, path, codes=(INVALID_INPUT, UNSUPPORTED, TOO_LARGE)):
    result = subprocess.run([decoder, path], capture_output=True, timeout=10)
    assert result.returncode in codes, (path, result.returncode, result.stderr[:200])
    assert not result.stdout, (path, len(result.stdout))


def transform(decoder, path):
    rng = random.Random(262)
    blocks = [[rng.randint(-2048, 2047) for _ in range(64)] for _ in range(64)]
    blocks += [[v] + [0]*63 for v in (-2048, -4, 0, 4, 2047)]
    path.write_bytes(b"".join(struct.pack(">64H", *(v+2048 for v in block)) for block in blocks))
    output = list(map(int, run(decoder, "--idct", path).split()))
    assert len(output) == len(blocks)*64
    weights = [[(math.cos(math.pi*(2*x+1)*u/16)/2 if u else 1/math.sqrt(8))
                for u in range(8)] for x in range(8)]
    for i, block in enumerate(blocks):
        for y in range(8):
            for x in range(8):
                exact = sum(v*weights[x][k%8]*weights[y][k//8] for k, v in enumerate(block))
                assert abs(output[i*64+y*8+x] - round(exact)) <= 1


def extensions(data, kind):
    for match in re.finditer(b"\x00\x00\x01\xb5", data):
        pos = match.end()
        if data[pos] >> 4 == kind:
            yield pos


def pack(bits):
    payload = bits + "0"*(-len(bits) % 8)
    return int(payload, 2).to_bytes(len(payload)//8, "big")


def row_tests(args, root):
    path = root/"rows.m2v"
    encode(args, path, "mpeg2video", size="512x266", source="color",
           options=("-frames:v", "1", "-bf", "0", "-g", "1"))
    data = path.read_bytes()
    header = data[:data.index(b"\0\0\1\1")]
    flat = "10010"*4 + "0010"*2
    rows = []
    for i in range(17):
        start = b"\0\0\1" + bytes([i+1])
        dc = "110" + ("1000" if i % 2 else "0111")
        first = pack("000110" + "11" + flat)
        rest = pack("000110" + "0111" + dc + "10" + flat[5:] + ("11"+flat)*30)
        rows.append(start+first+start+rest)
    path.write_bytes(header+b"".join(rows))
    expected = compare(args, path, 1)
    assert run(args.decoder, "--serial", path) == expected
    for i in (0, 8, 16):
        damaged = rows.copy()
        damaged[i] = damaged[i][:-2]
        path.write_bytes(header+b"".join(damaged))
        reject(args.decoder, path, (INVALID_INPUT,))


def coefficient_tests(args, root):
    def escape(run, level):
        return f"000001{run:06b}{level & 4095:012b}"

    # Table B.14 starts a non-intra block with 1s. In the first luma block
    # of this P picture, 10 means +1 even though it normally ends the block.
    path = root/"first-coefficient.m2v"
    encode(args, path, "mpeg2video", size="16x16", source="color", options=("-frames:v", "2", "-bf", "0"))
    data = path.read_bytes()
    header = data[:data.rindex(b"\0\0\1\1")+4]
    prefix = "0001101" + "01" + "1010"
    for short, level in (("10", 1), ("11", -1)):
        path.write_bytes(header+pack(prefix+short+"10"))
        expected = compare(args, path, 2)
        path.write_bytes(header+pack(prefix+escape(0, level)+"10"))
        assert run(args.decoder, path) == expected

    for table, eob, one, medium in ((0, "10", "11", "0000001000"),
                                    (1, "0110", "10", "0000001101")):
        path = root/f"coefficients-{table}.m2v"
        encode(args, path, "mpeg2video", size="16x16", source="color",
               options=("-frames:v", "1", "-bf", "0", "-g", "1", "-intra_vlc", str(table)))
        data = path.read_bytes()
        header = data[:data.index(b"\0\0\1\1")+4]
        prefix = "00011011" + ("100"+eob)*4 + "00"+eob + "00"

        starts = [prefix + (one+"0")*n for n in range(8)]
        codes = one+"1" + medium+"0" + "0000000000011011"+"1"
        escapes = escape(0, -1) + escape(16, 1) + escape(31, -1)
        path.write_bytes(b"".join(header+pack(start+codes+eob) for start in starts))
        expected = compare(args, path, len(starts))
        path.write_bytes(b"".join(header+pack(start+escapes+eob) for start in starts))
        assert run(args.decoder, path) == expected

        for level, clipped in ((2047, 255), (-2047, 0)):
            dense = prefix + escape(0, level)*63
            path.write_bytes(header+pack(dense+eob))
            assert run(args.decoder, path)[-64] == clipped
            path.write_bytes(header+pack(dense+one+"0"+eob))
            reject(args.decoder, path, (INVALID_INPUT,))

        # Padding a partial end code with zeroes would produce a valid EOB.
        for partial in (eob[:-1], one, "0000000000011011", escape(0, -1)[:-1]):
            bits = next(start+partial for start in starts if (len(start)+len(partial)) % 8 == 0)
            path.write_bytes(header+pack(bits))
            reject(args.decoder, path, (INVALID_INPUT,))
        for invalid in ("0"*16, escape(0, 0), escape(0, -2048), escape(63, 1)):
            path.write_bytes(header+pack(prefix+invalid+eob))
            reject(args.decoder, path, (INVALID_INPUT,))


def pts(t):
    t %= 1 << 33
    return bytes((0x21 | (t >> 29 & 14), t >> 22 & 255, (t >> 14 & 254) | 1, t >> 7 & 255, (t & 127)*2+1))


def pes(data, stamp=None):
    ts = b"" if stamp is None else pts(stamp)
    payload = bytes((128, 128 if ts else 0, len(ts)))+ts+data
    return b"\0\0\1\xe0"+struct.pack(">H", len(payload))+payload


def false_cue(args, root):
    raw = root/"open.m2v"
    encode(args, raw, "mpeg2video", options=("-frames:v", "4"))
    data = raw.read_bytes()
    positions = [m.start() for m in re.finditer(b"\0\0\1\0", data)]
    assert len(positions) == 4
    positions[0] = 0
    header = element(0x1a45dfa3, element(0x4282, b"matroska"))
    track = (element(0xd7, 1)+element(0x83, 1)+element(0x86, b"V_MPEG2")+
             element(0xe0, element(0xb0, 176)+element(0xba, 114)))
    segment = element(0x1549a966, element(0x2ad7b1, 1000000))+element(0x1654ae6b, element(0xae, track))
    blocks = []
    for start, end, pts in zip(positions, positions[1:]+[len(data)], (0, 120, 40, 80)):
        blocks.append(element(0xa3, struct.pack(">BhB", 0x81, pts, 0x80)+data[start:end]))
    segment += element(0x1f43b675, element(0xe7, 0)+blocks[0])
    cue = element(0xbb, element(0xb3, 40)+element(0xb7, element(0xf7, 1)+element(0xf1, len(segment))))
    segment += element(0x1f43b675, element(0xe7, 0)+b"".join(blocks[1:]))+element(0x1c53bb6b, cue)
    path = root/"false-cue.mkv"
    path.write_bytes(header+element(0x18538067, segment))
    expected = run(args.decoder, raw)
    assert run(args.decoder, path) == expected
    for flag in ("--seek-ms", "--warm-seek-ms"):
        assert run(args.decoder, flag, "40", path) == expected[len(expected)//4:]
    assert [p[0] for p in timing(args.decoder, path)] == [0, 40000000, 80000000, 120000000]
    bad = root/"no-reference.m2v"
    bad.write_bytes(data[:data.index(b"\0\0\1\0")]+data[positions[1]:positions[2]])
    reject(args.decoder, bad, (INVALID_INPUT,))


def boundary_tests(args, root):
    movie = root/"all-i.m2v"
    encode(args, movie, "mpeg2video", options=("-g", "1", "-bf", "0"))
    data = movie.read_bytes()
    units = [part for part in re.split(b"(?=\0\0\1\xb3)", data) if part]
    assert len(units) == 15
    pack = bytes.fromhex("000001ba4400040004010189c3f8")
    pieces = [pack]
    for i, unit in enumerate(units[:13]):
        offset = unit.index(b"\0\0\1\0")
        pieces += [pes(unit[:offset+2], (1 << 33)-3600+i*3600 if i % 2 == 0 else None),
                   pes(unit[offset+2:offset+5]), pes(unit[offset+5:])]
    pieces.append(pes(units[13]+units[14]))
    split = root/"split.bin"
    split.write_bytes(b"".join(pieces)+b"\0\0\1\xb9")
    assert run(args.decoder, split) == run(args.decoder, movie)
    assert timing(args.decoder, split) == timing(args.decoder, movie)
    assert run(args.decoder, "--seek-ms", "280", split) == run(args.decoder, "--warm-seek-ms", "280", movie)
    changed = root/"concat.m2v"
    changed.write_bytes(data+b"\0\0\1\xb7"+(root/"raw.m2v").read_bytes())
    assert run(args.decoder, changed) == run(args.decoder, movie)+run(args.decoder, root/"raw.m2v")
    bad = root/"bad.m2v"
    for payload in (data[:9], data[:45], units[0][:-40], pack+pes(units[0])[:-3],
                    pack+b"\0\0\1\xe0\0\x04\x80\x80\x08\0", data[:12]+b"\0\0\1\0\0"):
        bad.write_bytes(payload)
        reject(args.decoder, bad)
    oversized = bytearray(units[0])
    ext = next(extensions(oversized, 1))
    oversized[ext+1] |= 1
    oversized[ext+2] |= 0xe0
    bad.write_bytes(oversized)
    reject(args.decoder, bad, (7,))
    first = bytearray(units[0])
    at = first.index(b"\0\0\1\1")+4
    for payload in (first[:at]+b"\x08"+bytes(40), first[:at]+bytes(40)):
        bad.write_bytes(payload)
        reject(args.decoder, bad, (INVALID_INPUT,))
    speed = bytearray(first)
    speed[next(extensions(speed, 1))+5] |= 32
    bad.write_bytes(speed)
    assert timing(args.decoder, bad)[0][1] == 20000000
    for at in extensions(first, 8):
        first[at+3] |= 2
        bad.write_bytes(first)
        assert timing(args.decoder, bad)[0][1] == 80000000
        first[at+3] |= 128
        bad.write_bytes(first)
        assert timing(args.decoder, bad)[0][1] == 120000000
        first[at+2] &= 252
        first[at+2] |= 1
        bad.write_bytes(first)
        reject(args.decoder, bad, (UNSUPPORTED,))


def vectors(args, root):
    for line in Path(__file__).with_name("mpeg2-vectors.sha256").read_text().splitlines():
        digest, name = line.split()
        path = args.vectors/name
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        if name.endswith(".vob"):
            compare(args, path, 1)
        elif name.endswith(".mpg"):
            compare(args, path, 25, seek=True)
        else:
            if name.endswith(".ts"):
                raw = root/"fields.m2v"
                run(args.ffmpeg, "-v", "error", "-i", path, "-c:v", "copy", "-f", "mpeg2video", raw)
                path = raw
            reject(args.decoder, path, (UNSUPPORTED,))


FORMATS = (("raw.m2v", "mpeg2video", None), ("movie.mpg", "mpeg", "mp2"),
           ("dvd.vob", "dvd", "ac3"), ("video.mkv", "matroska", "libopus"))


def codec_tests(args, root):
    transform(args.decoder, root/"blocks")
    row_tests(args, root)
    coefficient_tests(args, root)
    for name, mux, audio in FORMATS:
        path = root/name
        encode(args, path, mux, audio)
        compare(args, path, 15, seek=True)
        assert timing(args.decoder, path)[0][4:] == [38, 33], name
    for name, opts in (("simple", ["-profile:v", "simple", "-bf", "0"]),
                       ("noisy", ["-vf", "noise=alls=14:allf=t+u:all_seed=262"]),
                       ("nonlinear", ["-non_linear_quant", "1", "-qmax", "28", "-intra_vlc", "1", "-dc", "10"]),
                       ("matrices", ["-intra_matrix", ",".join(str(8+i) for i in range(64))]),
                       ("closed", ["-flags", "+cgop", "-sc_threshold", "1000000000"])):
        path = root/(name+".m2v")
        encode(args, path, "mpeg2video", options=opts)
        compare(args, path, 15, seek=name == "closed")
    sparse = root/"sparse.mpg"
    encode(args, sparse, "mpeg", source="color")
    compare(args, sparse, 15, seek=True)
    field = root/"field.m2v"
    encode(args, field, "mpeg2video", options=("-flags", "+ildct+ilme", "-alternate_scan", "1"))
    reject(args.decoder, field, (UNSUPPORTED,))
    film = bytearray(field.read_bytes())
    for at in extensions(film, 8):
        film[at+3] |= 1
        film[at+4] |= 128
    field.write_bytes(film)
    compare(args, field, 15)
    for at in extensions(film, 8):
        film[at+3] |= 2
    field.write_bytes(film)
    assert [row[:2] for row in timing(args.decoder, field)] == [[i*60000000, 60000000] for i in range(15)]
    large = root/"parallel.m2v"
    encode(args, large, "mpeg2video", size="720x480", rate="30000/1001")
    assert run(args.decoder, "--serial", large) == run(args.decoder, large)
    assert [row[0] for row in timing(args.decoder, large)] == [i*1001000000//30 for i in range(18)]
    hd = root/"hd.m2v"
    encode(args, hd, "mpeg2video", size="1920x1080", rate="30", options=("-frames:v", "3"))
    compare(args, hd, 3)
    boundary_tests(args, root)
    false_cue(args, root)
    if args.vectors:
        vectors(args, root)


def player_tests(args, root):
    native = [args.player, "--media-engine", "native"]
    env = dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE="160x90", BULGAWATCH_TEST_NO_SUBTITLES="1",
               BULGAWATCH_TEST_DIAGNOSTICS="basic")
    for name, mux, audio in FORMATS:
        path = root/name
        encode(args, path, mux, audio, size="160x90")
        tracks = run(*native, "--list-tracks", path)
        assert b"video codec=mpeg2video" in tracks, tracks
        assert int(run(*native, "--probe", path)) == 15
        if audio in ("ac3", "mp2"):
            assert b"audio codec="+audio.encode() in tracks and b"selectable with --aid" in tracks, tracks
        result = subprocess.run([*native, "--stats", path], capture_output=True, env=env, timeout=15)
        stats = result.stderr.decode()
        assert result.returncode == 0, stats
        assert "decoded=15 presented=15 " in stats and "video_ended=true" in stats, stats
        assert "late_dropped=0 " in stats and "rebuffer_events=0 " in stats, stats
        status = "ended" if audio else "absent"
        assert "section=audio state="+status in stats and "audio_error=0" in stats, stats
        if audio:
            assert int(re.search(r" av_samples=(\d+)", stats)[1]) > 0, stats
            assert float(re.search(r" av_abs_max_ms=([0-9.]+)", stats)[1]) < 100, stats


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", default="ffmpeg")
    parser.add_argument("--vectors", type=Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--decoder")
    group.add_argument("--player")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        (player_tests if args.player else codec_tests)(args, Path(tmp))
