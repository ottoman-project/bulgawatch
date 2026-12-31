#!/usr/bin/env python3
import argparse
from array import array
from collections import defaultdict
import hashlib
import json
import os
import math
from pathlib import Path
import random
import subprocess
import tempfile

from probe_status import INVALID_INPUT, UNSUPPORTED


def run(*args):
    return subprocess.run(args, check=True, capture_output=True, timeout=90).stdout


def fnv(data):
    value = 2166136261
    for byte in data:
        value = ((value ^ byte) * 16777619) & 0xffffffff
    return value


def packets(path, ffprobe, binary):
    rows = json.loads(run(ffprobe, "-v", "error", "-show_packets", "-of", "json", path))["packets"]
    expected = defaultdict(list)
    contents = path.read_bytes()
    for packet in rows:
        index = packet["stream_index"]
        pos, size = int(packet["pos"]), int(packet["size"])
        expected[index].append((index, pos, size, packet["dts"], packet["pts"], packet.get("duration"),
                                "K" in packet["flags"], fnv(contents[pos:pos + size])))
    actual = []
    for line in run(binary, path).decode().splitlines():
        i, pos, size, dts, pts, duration, key, digest = line.split()
        actual.append((*map(int, (i, pos, size, dts, pts, duration)), key == "true", int(digest)))
    ordered = [packet for index in sorted(expected) for packet in expected[index]]
    for got, want in zip(actual, ordered, strict=True):
        if want[5] is None:
            want = (*want[:5], got[5], *want[6:])
        assert got == want, (path.name, got, want)
    print(f"{path.name}: {len(actual)} native packets match ffprobe")


def pcm_snr(path, args, samples):
    pcm = array("f", run(args.audio, path))
    ref = array("f", run(args.ffmpeg, "-v", "error", "-i", path, "-map", "0:a:0", "-f", "f32le", "-"))
    assert len(pcm) == samples and len(ref) >= samples, (path.name, len(pcm), len(ref), samples)
    error = sum((x - y) ** 2 for x, y in zip(pcm, ref))
    signal = sum(y * y for y in ref[:samples])
    snr = 10 * math.log10(signal / error) if error else math.inf
    assert signal > 0 and snr > 90, (path.name, snr)
    return snr


def damaged_slices(path, root, args):
    packet = json.loads(run(args.ffprobe, "-v", "error", "-select_streams", "v:0", "-read_intervals",
                            "%+#1", "-show_packets", "-of", "json", path))["packets"][0]
    data = path.read_bytes()
    pos = int(packet["pos"])
    end = pos + int(packet["size"])
    slices = []
    while pos < end:
        size = int.from_bytes(data[pos:pos + 4], "big")
        assert 0 < size <= end - pos - 4
        if data[pos + 4] & 31 == 5:
            slices.append(pos + 4)
        pos += 4 + size
    assert len(slices) >= 3
    def reject(damaged, label):
        output = root / f"damaged-slice-{label}.mp4"
        output.write_bytes(damaged)
        result = subprocess.run([args.video, output], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and not result.stdout, (path.name, label, result.returncode)

    middle = len(slices) // 2
    for i in (0, middle, len(slices) - 1):
        damaged = bytearray(data)
        damaged[slices[i]] = 12
        reject(damaged, f"missing-{i}")

    pos = slices[middle] + 1
    prefix = int.from_bytes(data[pos:pos+3], "big")
    zeros = 24 - prefix.bit_length()
    shift = 23 - 2*zeros
    value = (prefix >> shift) - 1
    for delta in (-1, 1):
        if len(ue(value + delta)) == len(ue(value)):
            damaged = bytearray(data)
            damaged[pos:pos+3] = (prefix + (delta << shift)).to_bytes(3, "big")
            reject(damaged, f"boundary-{delta}")

    start = slices[1] - 4
    split = slices[2] - 4
    limit = split + 4 + int.from_bytes(data[split:split+4], "big")
    reject(data[:start] + data[split:limit] + data[start:split] + data[limit:], "reordered")


def check_frame_window(root, path, args):
    def observe(movie, probe="--check-avc-frames"):
        return [list(map(int, line.split())) for line in
                run(args.video, probe, movie).splitlines()]

    rows = observe(path)
    assert len(rows) == 3 and all(end == 48 and error == 0 for _, end, error, _ in rows)
    first, _, _, budget = rows[0]
    if budget < 2:
        return
    assert 0 < first < 48 and all(r[0] == first for r in rows)
    bulk_first = first
    if path.stem.startswith(("frame-p-", "frame-b")):
        depth, end, error, _ = observe(path, "--check-avc-depth")[0]
        assert end == 48 and error == 0 and depth > budget, (path, depth, budget)
    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", path))["packets"]
    probe = "--check-avc-frames"
    if path.stem.startswith("frame-b"):
        frames = json.loads(run(args.ffprobe, "-v", "error", "-show_frames", "-show_entries",
                                "frame=pkt_pos,pict_type", "-of", "json", path))["frames"]
        types = {f["pkt_pos"]: f["pict_type"] for f in frames}
        assert [types[p["pos"]] for p in packets[:4]] == ["I", "P", "B", "B"]
        data = path.read_bytes()
        for i in (2, 3):
            at = int(packets[i]["pos"])
            assert data[at+4] & 31 == 1 and bool(data[at+4] & 0x60) == (i == 2)
        assert observe(path, "--check-avc-disposable-b")[0][:3] == [4, 48, 0]
        probe = "--check-avc-reference-b"
        first, end, error, _ = observe(path, probe)[0]
        assert (first, end, error) == (3, 48, 0)
    indices = [first, first-1] if path.stem.startswith(("frame-p-", "frame-b")) else [first]
    cases = [(index, probe, first if index == first else -1) for index in indices]
    if path.stem.startswith(("frame-p-", "frame-b")):
        cases.append((bulk_first+budget-1, "--check-avc-frames", bulk_first))
    if path.stem == "frame-b" and budget == 4:
        run(args.video, "--check-avc-rollover", path)
        for reference in (True, False):
            index = next(i for i in range(18, 31) if types[packets[i]["pos"]] == "B" and
                         bool(data[int(packets[i]["pos"])+4] & 0x60) == reference)
            cases.append((index, "--check-avc-frames", bulk_first))
    for index, failure_probe, expected_queue in cases:
        pkt = packets[index]
        pos = int(pkt["pos"]); end = pos + int(pkt["size"])
        data = bytearray(path.read_bytes())
        while pos < end:
            length = int.from_bytes(data[pos:pos+4], "big")
            if data[pos+4] & 31 in (1, 5):
                break
            pos += 4 + length
        assert pos < end and length > 128
        keep = length // 2 if index < first else 64
        at = pos + 4 + keep
        remaining = length - keep - 4
        data[pos:pos+4] = keep.to_bytes(4, "big")
        data[at:at+4] = remaining.to_bytes(4, "big")
        data[at+4:at+4+remaining] = b"\x0c" + b"\xff" * (remaining-2) + b"\x80"
        damaged = root / "frame-lookahead-error.mp4"
        damaged.write_bytes(data)
        failures = observe(damaged, failure_probe)
        assert all(q == expected_queue and at == index and err < 0 for q, at, err, _ in failures), failures


def avc_large_windows(root, args):
    path = root / "avc-4k-pairs.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "color=s=3840x2160:r=24",
        "-frames:v", "6", "-c:v", "libx264", "-x264-params", "keyint=1:slices=4:threads=4", path)
    first, count, error, budget = map(int, run(args.video, "--check-avc-playback-pairs", path).split())
    assert count == 6 and error == 0 and (budget < 2 or first > 0)

    for width, bframes, pyramid, frames, lanes in ((3840, 0, "normal", 12, 4),
                                                  (3840, 3, "normal", 12, 4),
                                                  (5120, 3, "none", 15, 3)):
        path = root / f"avc-chain-{width}-{bframes}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"color=s={width}x2160:r=24",
            "-frames:v", str(frames), "-c:v", "libx264", "-x264-params",
            f"threads=2:slices=1:keyint=100:scenecut=0:bframes={bframes}:b-adapt=0:b-pyramid={pyramid}", path)
        depth, count, error, budget = map(int, run(args.video, "--check-avc-depth", path).split())
        expected = 1+min(6, os.cpu_count())+2 if width == 3840 else 4
        assert count == frames and error == 0 and (budget < lanes or depth == expected), (width, bframes, depth, budget)


def avc_moving_bands(root, args):
    for name, params in (("p", "bframes=0:ref=4:weightp=2:8x8dct=1"),
                         ("temporal", "bframes=4:b-adapt=0:b-pyramid=normal:direct=temporal:ref=4"),
                         ("spatial", "bframes=3:b-adapt=0:direct=spatial:cabac=0:constrained-intra=1"),
                         ("unfiltered", "bframes=2:b-adapt=0:no-deblock=1"),
                         ("slices", "slices=5:bframes=3:b-adapt=0:direct=temporal:ref=4"),
                         ("many-slices", "slice-max-mbs=333:bframes=2:b-adapt=0:direct=spatial:constrained-intra=1"),
                         ("slices-unfiltered", "slices=4:bframes=0:cabac=0:no-deblock=1")):
        path = root / f"avc-band-{name}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=1296x850:rate=24,noise=alls=8:allf=t",
            "-vf", "rotate=0.02*t,format=yuv420p", "-frames:v", "20", "-c:v", "libx264", "-preset", "fast",
            "-x264-params", f"threads=2:keyint=100:scenecut=0:{params if 'slice' in params else 'slices=1:'+params}", path)
        expected = run(args.ffmpeg, "-v", "error", "-i", path, "-f", "rawvideo", "-")
        assert len(expected) == 20*1296*850*3//2 and run(args.video, path) == expected, name


def avc_pictures(root, args):
    cases = [
        ("cavlc", "baseline", "cabac=0:ref=2:slices=4"),
        ("weighted", "main", "cabac=0:ref=4:weightp=2:slice-max-mbs=13"),
        ("cabac-0", "main", "cabac-idc=0:ref=4"),
        ("cabac-1", "main", "cabac-idc=1:ref=4:slices=4:constrained-intra=1"),
        ("cabac-2", "main", "cabac-idc=2:ref=4:slice-max-mbs=13:weightp=2"),
        ("intra", "main", "keyint=1:slices=4"),
        ("high-cavlc", "high", "8x8dct=1:cabac=0:slice-max-mbs=13:ref=3"),
        ("constrained-cavlc", "high", "cabac=0:constrained-intra=1:slice-max-mbs=13:ref=3"),
        ("high-jvt", "high", "8x8dct=1:cqm=jvt:slices=3:ref=4"),
        ("high-custom", "high", "cqm4iy=" + ",".join(str(i+7) for i in range(16)) +
         ":cqm8py=" + ",".join(str(1+(9*i)%200) for i in range(64))),
        ("b-cavlc", "main", "bframes=3:b-adapt=0:b-pyramid=none:cabac=0:direct=spatial:weightb=0"),
        ("b-spatial", "main", "bframes=3:b-adapt=0:b-pyramid=normal:cabac-idc=1:direct=spatial:ref=4:weightb=1:slices=3"),
        ("b-temporal", "high", "bframes=4:b-adapt=0:cabac-idc=2:direct=temporal:ref=4:slice-max-mbs=13"),
        ("frame-p-cavlc", "baseline", "cabac=0:ref=1:slices=1:keyint=17"),
        ("frame-p-cabac", "high", "ref=4:weightp=2:8x8dct=1:slices=1"),
        ("frame-p-unfiltered", "main", "ref=2:slices=1:no-deblock=1"),
        ("frame-b", "high", "ref=4:bframes=3:b-adapt=0:b-pyramid=normal:direct=temporal:slices=1"),
        ("frame-b-spatial", "main", "ref=4:bframes=3:b-adapt=0:b-pyramid=normal:direct=spatial:slices=1:cabac=0:no-deblock=1"),
        ("frame-idr", "high", "keyint=1:slices=3"),
        ("b-pyramid", "high", "keyint=200:bframes=3:b-adapt=0:cabac=0:direct=temporal:ref=4:weightb=1"),
        ("parallel-cabac", "high", "bframes=4:b-adapt=0:direct=temporal:ref=4:slice-max-mbs=97"),
        ("parallel-b-skip-cabac", "main", "bframes=3:b-adapt=0:direct=spatial:ref=3:weightb=1:slice-max-mbs=97"),
        ("parallel-b-skip-cavlc", "main", "bframes=3:b-adapt=0:direct=spatial:ref=3:weightb=0:cabac=0:slice-max-mbs=97"),
        ("parallel-cavlc", "main", "cabac=0:ref=3:slices=5:sliced-threads=1:threads=5"),
        ("high-intra", "high", "keyint=1:8x8dct=1:partitions=i8x8,p8x8:crf=12"),
    ]
    for name, profile, params in cases:
        path = root / f"{name}.mp4"
        filters = ["-vf", "fade=in:0:16,fade=out:32:16"] if "weightp" in params else []
        width = 238 if "constrained-intra=1" in params else 174
        height = 110
        if name.startswith(("parallel-", "frame-")):
            width, height = 510, 302
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={width}x{height}:rate=24:duration=2",
            *filters, "-c:v", "libx264", "-g", "32", "-bf", "0", "-profile:v", profile,
            "-x264-params", f"scenecut=0:{params}", path)
        expected = run(args.ffmpeg, "-v", "error", "-i", path, "-pix_fmt", "yuv420p", "-f", "rawvideo", "-")
        actual = run(args.video, path)
        assert len(expected) == 48 * width * height * 3 // 2 and actual == expected, f"{name}: YUV mismatch"
        if args.player:
            assert run(args.player, "--media-engine", "native", "--probe", path).strip() == b"48"
        if name.startswith("frame-"):
            check_frame_window(root, path, args)
            if name.startswith("frame-p-"):
                first, count, error, budget = map(int, run(args.video, "--check-avc-playback-pairs", path).split())
                assert count == 48 and error == 0 and (budget < 2 or first > 0)
            assert run(args.video, "--group-seek-tick", "0", path) == expected
        if name in ("weighted", "cabac-2", "parallel-cabac", "parallel-cavlc"):
            damaged_slices(path, root, args)
        if name.startswith("b-"):
            rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", path))["packets"]
            pts = [int(row["pts"]) for row in rows]
            assert pts != sorted(pts), f"{name}: expected reordered samples"
            if name == "b-temporal":
                fragmented = root / "b-fragments.mp4"
                run(args.ffmpeg, "-v", "error", "-i", path, "-c", "copy", "-movflags",
                    "+empty_moov+default_base_moof+frag_keyframe+negative_cts_offsets", fragmented)
                native_rows = run(args.packets, fragmented).decode().splitlines()
                assert [int(row.split()[4]) for row in native_rows] == pts
                assert run(args.video, fragmented) == expected
        if name == "high-jvt":
            cropped = root / "four-sided-crop.mp4"
            run(args.ffmpeg, "-v", "error", "-i", path, "-c", "copy", "-bsf:v",
                "h264_metadata=crop_left=6:crop_right=4:crop_top=2:crop_bottom=4", cropped)
            view = bytearray()
            pos = 0
            for _ in range(48):
                for sub in (1, 2, 2):
                    stride = 174 // sub
                    for y in range(2 // sub, 108 // sub):
                        start = pos + y * stride
                        view.extend(expected[start + 6 // sub:start + 172 // sub])
                    pos += stride * (110 // sub)
            assert run(args.video, cropped) == view
        print(f"{name}: all 48 cropped pictures match")


def ue(value):
    digits = f"{value + 1:b}"
    return "0" * (len(digits) - 1) + digits

def se(value):
    return ue(2 * abs(value) - (value > 0))

def align(bits):
    return bits + "0" * (-len(bits) % 8)

def nal(header, syntax):
    bits = align(syntax + "1")
    raw = (int(bits, 2)).to_bytes(len(bits) // 8, "big")
    return escaped_nal(bytes([header]), raw)


def escaped_nal(header, raw):
    data = bytearray([0, 0, 0, 1]) + header
    zeros = 0
    for value in raw:
        if zeros == 2 and value <= 3:
            data.append(3)
            zeros = 0
        data.append(value)
        zeros = zeros + 1 if value == 0 else 0
    return data


def cabac_pcm_restart(root, args):
    # One Main-profile I_PCM macroblock. H.264 Tables 9-12 and 9-44 give
    # context 3 an LPS range of 22 at QP 26. Four bits renormalize it.
    sps = f"{77:08b}{0:08b}{10:08b}" + ue(0)*2 + ue(2) + ue(1) + "0" + ue(0)*2 + "1100"
    pps = ue(0)*2 + "10" + ue(0)*3 + "000" + se(0)*3 + "100"
    header = ue(0) + ue(2) + ue(0) + "0000" + ue(0) + "00" + se(0) + ue(1)
    header += "1" * (-len(header) % 8)
    pcm = bytes((i*23+7) % 256 for i in range(384))
    syntax = header + align(f"{509:09b}" + "1111") + "".join(f"{v:08b}" for v in pcm)
    for name, tail in (("complete", "11111110"), ("truncated", "1111111")):
        # nal() adds the final stop bit. The restarted engine needs nine
        # bits even when its very first decision is end_of_slice_flag.
        annex = root / f"cabac-pcm-{name}.264"
        annex.write_bytes(nal(0x67, sps) + nal(0x68, pps) + nal(0x65, syntax + tail))
        path = annex.with_suffix(".mp4")
        run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", path)
        if name == "complete":
            assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", path, "-f", "rawvideo", "-") == pcm
            assert run(args.video, path) == pcm
        else:
            result = subprocess.run([args.video, path], capture_output=True, timeout=90)
            assert result.returncode == INVALID_INPUT and not result.stdout


def changing_slices(root, args):
    cols, rows = 32, 20
    total = cols * rows
    sps = f"{77:08b}{0:08b}{30:08b}" + ue(0)*2 + ue(2) + ue(1) + "0" + ue(cols-1) + ue(rows-1) + "1100"
    pps = ue(0)*2 + "00" + ue(0)*3 + "000" + se(0)*3 + "100"
    stream = nal(0x67, sps) + nal(0x68, pps)
    boundaries = [[], [77, 353], [97, 204, 291, 400, 510], [], [151, 320, 503]]
    for frame, cuts in enumerate(boundaries):
        for i, (first, end) in enumerate(zip([0, *cuts], [*cuts, total], strict=True)):
            intra = frame == 0 or (frame == 2 and i % 2 == 0)
            mode = (i + frame) % 3
            syntax = ue(first) + ue(2 if intra else 0) + ue(0) + f"{frame:04b}"
            if frame == 0:
                syntax += ue(0) + "00"
            else:
                syntax += ("00" if not intra else "") + "0"
            syntax += se(0) + ue(mode) + (se(0)*2 if mode != 1 else "")
            if intra:
                parts = []
                for mb in range(first, end):
                    parts.append(align(syntax + ue(25)))
                    syntax = ""
                    for plane, samples in enumerate((256, 64, 64)):
                        parts.append(f"{(17*frame+9*mb+53*plane)%256:08b}" * samples)
                syntax = "".join(parts)
            else:
                if frame == 1 and i == 1:
                    good_run = nal(0x41, syntax + ue(end-first))[4:]
                    long_run = nal(0x41, syntax + ue(end-first+1))[4:]
                syntax += ue(end-first)
            stream += nal(0x65 if frame == 0 else 0x41, syntax)
    annex = root / "changing-slices.264"
    annex.write_bytes(stream)
    movie = annex.with_suffix(".mp4")
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", movie)
    expected = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
    assert len(expected) == len(boundaries)*total*384
    for _ in range(3):
        assert run(args.video, movie) == expected

    data = movie.read_bytes()
    assert len(good_run) == len(long_run) and data.count(good_run) == 1
    damaged = root / "oversized-skip.mp4"
    damaged.write_bytes(data.replace(good_run, long_run))
    result = subprocess.run([args.video, damaged], capture_output=True, timeout=90)
    assert result.returncode == INVALID_INPUT and result.stdout in (b"", expected[:total*384])


def fractional_motion(root, args):
    sps = f"{66:08b}{0:08b}{20:08b}" + ue(0)*3 + ue(6) + ue(1) + "0" + ue(2)*2 + "1100"
    pps = ue(0)*2 + "00" + ue(0)*3 + "000" + se(0)*3 + "100"
    stream = nal(0x67, sps) + nal(0x68, pps)
    for mb in range(9):
        header = ue(mb) + ue(2) + ue(0) + "0000" + ue(0) + "0"*10 + "00" + se(0) + ue(1)
        pcm = bytes((31*x + 17*y + 13*x*y + 47*mb + 61*plane) % 256
                    for plane, size in enumerate((16, 8, 8)) for y in range(size) for x in range(size))
        stream += nal(0x65, align(header + ue(25)) + "".join(f"{v:08b}" for v in pcm))
    for phase in range(64):
        for mb in range(9):
            x, y = mb % 3, mb // 3
            distance = 256 if (phase & 8) else 8
            dx = phase % 8 + (x-1)*distance
            dy = phase // 8 + (y-1)*distance
            kind = (phase + mb) % 4
            header = ue(mb) + ue(0)*2 + "0001" + f"{2*(phase+1):010b}" + "00" + se(0) + ue(1)
            parts = ue(0) + ue(kind)
            if kind == 3:
                parts += "".join(map(ue, (0, 1, 2, 3)))
                vectors = 1 + 2 + 2 + 4
            else:
                vectors = 1 if kind == 0 else 2
            parts += se(dx) + se(dy) + se(0)*(2*(vectors-1))
            stream += nal(0x01, header + parts + ue(0))
    annex = root / "fractional.264"
    annex.write_bytes(stream)
    movie = annex.with_suffix(".mp4")
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", movie)
    expected = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert len(expected) == 65*48*48*3//2 and run(args.video, movie) == expected
    print("Fractional luma and chroma interpolation matches at all phases and picture edges")


def reference_marking(root, args):
    def picture(frame, *, idr=False, luma=None, select=(), marking=(), weights=None, reference=True):
        bits = ue(0) + ue(2 if idr else 0) + ue(0) + f"{frame:04b}"
        if idr:
            bits += ue(0) + "01"
        else:
            bits += "0"
            bits += "1" + "".join(map(ue, (*select, 3))) if select else "0"
            if weights:
                y_shift, y_scale, y_offset, cb_scale, cb_offset, cr_scale, cr_offset = weights
                bits += ue(y_shift) + ue(0) + "1" + se(y_scale) + se(y_offset)
                bits += "1" + "".join(map(se, (cb_scale, cb_offset, cr_scale, cr_offset)))
            else:
                bits += "1100"
            if reference:
                bits += "1" + "".join(map(ue, (*marking, 0))) if marking else "0"
        bits += ue(0)
        if luma is None:
            bits += ue(1)
        else:
            if not idr:
                bits += ue(0)
            bits = align(bits + ue(25 if idr else 30))
            bits += f"{luma:08b}" * 256 + "10000000" * 128
        return nal(0x65 if idr else (0x41 if reference else 0x01), bits)

    sps = f"{77:08b}{0:08b}{10:08b}" + ue(0) + ue(0) + ue(2) + ue(3) + "0" + ue(0) * 2 + "1100"
    pps = ue(0) * 2 + "00" + ue(0) * 3 + "100" + ue(0) * 3 + "000"
    stream = (nal(0x67, sps) + nal(0x68, pps) +
              picture(0, idr=True, luma=24) +
              picture(1, luma=50, marking=(4, 2, 6, 1)) +
              picture(2, select=(2, 1)) +
              picture(3, select=(2, 0), marking=(1, 0, 2, 1)) +
              picture(4, luma=80, marking=(3, 0, 1)) +
              picture(5, select=(2, 1), marking=(5,)) +
              picture(1, select=(0, 0)) +
              picture(2, weights=(5, -128, 127, -128, 127, 127, -128), reference=False) +
              picture(2))
    annex = root / "marking.264"
    annex.write_bytes(stream)
    path = root / "marking.mp4"
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", path)
    neutral = bytes([128]) * 128
    expected = b"".join(bytes([y]) * 256 + neutral for y in (24, 50, 50, 24, 80, 24, 24))
    expected += bytes([31]) * 256 + bytes(64) + bytes([255]) * 64 + bytes([24]) * 256 + neutral
    assert run(args.ffmpeg, "-v", "error", "-i", path, "-f", "rawvideo", "-") == expected
    assert run(args.video, path) == expected
    print("All six memory management operations, non-reference output and signed P weights match")


def b_weights(root, args):
    sps = f"{77:08b}{0:08b}{10:08b}" + ue(0) * 2 + ue(1) + "0"
    sps += se(-6) + se(1) + ue(2) + se(8) + se(6) + ue(3) + "0" + ue(0) * 2 + "1100"

    def pps(index, mode):
        return nal(0x68, ue(index) + ue(0) + "01" + ue(0)*3 + "0" + f"{mode:02b}" + se(0)*3 + "000")

    def header(kind, index, frame, delta):
        bits = ue(0) + ue(kind) + ue(index) + f"{frame:04b}"
        if kind == 2:
            bits += ue(0)
        return bits + se(delta) + se(0)

    def pcm(bits, luma):
        return align(bits) + f"{luma:08b}" * 256 + "10000000" * 128

    stream = nal(0x67, sps) + pps(0, 2) + pps(1, 1)
    stream += nal(0x65, pcm(header(2, 0, 0, 0) + "00" + se(0) + ue(25), 24))
    stream += nal(0x41, pcm(header(0, 0, 1, 0) + "000" + se(0) + ue(0) + ue(30), 100))
    for i, kind in enumerate((3, 3, 2)):
        explicit = int(i != 0)
        bits = header(1, explicit, 2, i*2) + "1000"
        if explicit:
            bits += ue(1) + ue(0)
            for values in ((3, 4, -1, 2, 1, 0), (1, 10, 2, 4, 1, 0)):
                bits += "1" + "".join(map(se, values[:2])) + "1" + "".join(map(se, values[2:]))
        bits += se(0) + ue(0) + ue(kind) + se(0) * (4 if kind == 3 else 2) + ue(0)
        stream += nal(0x01, bits)
    annex = root / "b-weights.264"
    annex.write_bytes(stream)
    path = root / "b-weights.mp4"
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", "-bsf:v",
        r"setts=pts=if(eq(N\,1)\,4\,if(gt(N\,1)\,N-1\,0)):dts=N-2:duration=1:time_base=1/24",
        "-video_track_timescale", "24", path)
    expected = b"".join(bytes([y])*256 + bytes([cb])*64 + bytes([128])*64
                        for y, cb in ((24, 128), (43, 128), (50, 67), (60, 255), (100, 128)))
    assert run(args.ffmpeg, "-v", "error", "-i", path, "-fps_mode", "passthrough", "-f", "rawvideo", "-") == expected
    assert run(args.video, path) == expected
    print("Type 1 picture order, implicit and signed explicit B weights match")


def integer_bipred(root, args):
    cols, rows = 3, 2
    sps = f"{77:08b}{0:08b}{10:08b}" + ue(0)*4 + ue(2) + "0" + ue(cols-1) + ue(rows-1) + "1100"
    pps = ue(0)*2 + "00" + ue(0)*3 + "001" + se(0)*3 + "100"
    stream = nal(0x67, sps) + nal(0x68, pps)
    for frame in range(2):
        for mb in range(cols*rows):
            header = ue(mb) + ue(2 if frame == 0 else 0) + ue(0) + f"{frame:04b}"
            if frame == 0:
                header += ue(0) + "0000" + "00" + se(0) + ue(1) + ue(25)
            else:
                header += "0100" + "000" + se(0) + ue(1) + ue(0) + ue(30)
            pcm = bytes((frame*103 + plane*37 + mb*41 + 11*x + 23*y + x*y) % 256
                        for plane, n in enumerate((16, 8, 8)) for y in range(n) for x in range(n))
            stream += nal(0x65 if frame == 0 else 0x41, align(header) + "".join(f"{v:08b}" for v in pcm))

    vectors = [(8, 8, 16, 0), (-8, 8, 8, 0), (8, -8, -8, 8),
               (8, -8, 16, 0), (-8, -8, 8, 0), (-8, 0, -16, -8)]
    for mb, motion in enumerate(vectors):
        header = ue(mb) + ue(1) + ue(0) + "0010" + "0010" + "1000"
        denom = 6 if mb % 3 != 1 else 2
        total = 2 << denom
        weight = (total//2, 0, total-1)[mb%3]
        header += ue(denom) + ue(3)
        for y, cb, cr in ((weight, 3, 12), (total-weight, 13, 4)):
            header += "1" + se(y) + se(0) + "1" + se(cb) + se(0) + se(cr) + se(0)
        stream += nal(0x01, header + se(0) + ue(1) + ue(0) + ue(3) + "".join(map(se, motion)) + ue(0))
    annex = root / "integer-bipred.264"
    annex.write_bytes(stream)
    path = annex.with_suffix(".mp4")
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", "-bsf:v",
        r"setts=pts=if(eq(N\,1)\,2\,if(eq(N\,2)\,1\,0)):dts=N-1:duration=1:time_base=1/24", path)
    expected = run(args.ffmpeg, "-v", "error", "-xerror", "-i", path, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert len(expected) == 3 * cols*rows*384 and run(args.video, path) == expected


def direct_granularity(root, args):
    pps = ue(0)*2 + "00" + ue(0)*3 + "000" + se(0)*3 + "000"
    gradient = bytes((x*11+y*3) % 256 for y in range(16) for x in range(16)) + bytes([128])*128
    def header(kind, frame, poc):
        idr_id = ue(0) if kind == 2 else ""
        return ue(0) + ue(kind) + ue(0) + f"{frame:04b}" + idr_id + f"{poc:04b}"

    cols, rows = 32, 16
    pcm = "".join(f"{b:08b}" for b in gradient)
    intra = align(header(2, 0, 0) + "00" + se(0) + ue(25)) + pcm
    intra += (align(ue(25)) + pcm) * (cols*rows-1)
    pred = header(0, 1, 2) + "000" + se(0)
    for row in range(rows):
        pred += ue(cols-1 if row else 0) + ue(4) + ue(3)*4
        for i in range(16):
            pred += se(((i+row)%5-2)*3) + se((i%3-1)*2)
        pred += ue(0)
    pred += ue(cols-1)
    direct = header(1, 2, 1) + "0000" + se(0) + ue(cols*rows)
    results = []
    for flag in (0, 1):
        sps = f"{77:08b}{0:08b}{22:08b}" + ue(0)*4 + ue(2) + "0" + ue(cols-1) + ue(rows-1) + f"1{flag}00"
        annex = root / f"direct-{flag}.264"
        annex.write_bytes(nal(0x67, sps) + nal(0x68, pps) + nal(0x65, intra) + nal(0x41, pred) + nal(0x01, direct))
        movie = annex.with_suffix(".mp4")
        run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", "-bsf:v",
            r"setts=pts=if(eq(N\,1)\,2\,if(eq(N\,2)\,1\,0)):dts=N-1:duration=1:time_base=1/24",
            "-video_track_timescale", "24", movie)
        ref = run(args.ffmpeg, "-v", "error", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
        size = cols*rows*384
        assert len(ref) == 3*size and ref[:16] == gradient[:16] and run(args.video, movie) == ref
        first, end, error, budget = map(int, run(args.video, "--check-avc-playback-pairs", movie).split())
        assert end == 3 and error == 0 and (budget < 2 or first == 2)
        results.append(ref)
    assert results[0][size:2*size] != results[1][size:2*size] and results[0][2*size:] == results[1][2*size:]
    print("4x4 and 8x8 temporal direct inference match")


def hevc_packet_nals(data, packet):
    pos = int(packet["pos"])
    end = pos + int(packet["size"])
    while pos < end:
        size = int.from_bytes(data[pos:pos+4], "big")
        assert 2 <= size <= end-pos-4
        yield data[pos+4] >> 1, pos+4, size
        pos += 4+size


def hevc_nals(data, packet):
    return {kind: (start, size) for kind, start, size in hevc_packet_nals(data, packet)}


def hevc_slice_count(data, packet):
    return sum(kind < 32 for kind, _, _ in hevc_packet_nals(data, packet))


def empty_hevc_config(data):
    marker = data.index(b"hvcC")
    arrays = marker+4+23
    box_end = marker-4+int.from_bytes(data[marker-4:marker], "big")
    assert data[arrays-1] and box_end-arrays >= 8
    inband = bytearray(data)
    inband[marker-4:marker] = (31).to_bytes(4, "big")
    inband[arrays-1] = 0
    inband[arrays:arrays+8] = (box_end-arrays).to_bytes(4, "big") + b"free"
    return inband


def hevc_variants(path, root, args, expected):
    data = path.read_bytes()
    packet = json.loads(run(args.ffprobe, "-v", "error", "-select_streams", "v:0", "-read_intervals",
                            "%+#1", "-show_packets", "-of", "json", path))["packets"][0]
    nals = hevc_nals(data, packet)
    assert {32, 33, 34} <= nals.keys(), "hev1 fixture requires in-band VPS, SPS and PPS"

    inband = empty_hevc_config(data)
    variant = root / "inband-parameters.mp4"
    variant.write_bytes(inband)
    assert run(args.video, variant) == expected

    kind, = nals.keys() & {19, 20}
    start, size = nals[kind]
    alternate = bytearray(data)
    alternate[start] = (39-kind) << 1
    variant = root / "alternate-idr.mp4"
    variant.write_bytes(alternate)
    assert run(args.video, variant) == expected

    invalid_header = bytearray(data)
    invalid_header[start+1] &= 0xf8
    truncated = bytearray(data)
    truncated[start-4:start] = (size-12).to_bytes(4, "big")
    truncated[start+size-12:start+size] = (8).to_bytes(4, "big") + bytes([38 << 1, 1]) + b"\xff"*5 + b"\x80"
    for label, damaged in (("temporal-id", invalid_header), ("truncated-cabac", truncated)):
        variant = root / f"hevc-{label}.mp4"
        variant.write_bytes(damaged)
        result = subprocess.run([args.video, variant], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and not result.stdout, (label, result.returncode)


def hevc_reference_cycle(root, args):
    stride = 128*96*3//2
    rng = random.Random(265)
    source = b"".join(rng.randbytes(stride) for _ in range(6)) * 3
    movie = root / "hevc-reference-cycle.mp4"
    subprocess.run([args.ffmpeg, "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p",
                    "-s", "128x96", "-r", "24", "-i", "-", "-c:v", "libx265", "-x265-params",
                    "log-level=error:pools=1:frame-threads=1:ref=6:bframes=0:ctu=32:lossless=1:"
                    "weightp=0:rd=4:limit-refs=0:scenecut=0:keyint=200", movie],
                   input=source, check=True, capture_output=True, timeout=90)
    sizes = run(args.ffprobe, "-v", "error", "-show_entries", "packet=size", "-of", "csv=p=0", movie)
    sizes = [int(size) for size in sizes.splitlines()]
    assert len(sizes) == 18 and max(sizes[6:]) < stride//16, sizes
    assert run(args.ffmpeg, "-v", "error", "-i", movie, "-f", "rawvideo", "-pix_fmt", "yuv420p", "-") == source
    assert run(args.video, movie) == source


def hevc_p_frames(root, args):
    for name, width, height, count, options in (
            ("partitions", 318, 242, 36, "ref=4:ctu=32:wpp=1:rd=5:rect=1:amp=1:tu-inter-depth=3:log2-max-poc-lsb=4"),
            ("weighted", 192, 144, 24, "ref=5:ctu=32:weightp=1:constrained-intra=1"),
            ("bypass", 144, 96, 12, "ref=1:ctu=16:lossless=1:temporal-mvp=0:wpp=0")):
        movie = root / f"hevc-p-{name}.mp4"
        filters = ["-vf", "fade=in:0:15"] if name == "weighted" else []
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={width}x{height}:rate=24",
            "-frames:v", str(count), *filters, "-c:v", "libx265", "-x265-params",
            "log-level=error:pools=2:frame-threads=1:bframes=0:scenecut=0:keyint=200:"+options, movie)
        ref = run(args.ffmpeg, "-v", "error", "-i", movie, "-f", "rawvideo", "-pix_fmt", "yuv420p", "-")
        stride = width*height*3//2
        assert len(ref) == count*stride and run(args.video, movie) == ref, name
        if args.player:
            assert run(args.player, "--media-engine", "native", "--probe", movie).strip() == str(count).encode()
        if name != "partitions":
            continue
        run(args.video, "--check-hevc-retry", movie)
        fragment = root / "hevc-p-fragmented.mp4"
        run(args.ffmpeg, "-v", "error", "-i", movie, "-c", "copy", "-tag:v", "hvc1",
            "-movflags", "+empty_moov+default_base_moof+frag_keyframe", fragment)
        assert run(args.video, fragment) == ref

        data = movie.read_bytes()
        rows = json.loads(run(args.ffprobe, "-v", "error", "-select_streams", "v:0",
                              "-show_packets", "-of", "json", movie))["packets"]
        assert len(rows) == count
        for index in (count-1, count-2):
            damaged = bytearray(data)
            start, size = hevc_nals(data, rows[index])[1]
            damaged[start] = 0
            variant = root / f"hevc-disposable-{index}.mp4"
            variant.write_bytes(damaged)
            result = subprocess.run([args.video, variant], capture_output=True, timeout=90)
            if index == count-1:
                assert result.returncode == 0 and result.stdout == ref
            else:
                assert result.returncode != 0 and result.stdout == ref[:-stride]
        damaged = bytearray(data)
        start, size = hevc_nals(data, rows[4])[1]
        assert size > 20
        damaged[start-4:start] = (size-12).to_bytes(4, "big")
        damaged[start+size-12:start+size] = (8).to_bytes(4, "big") + bytes([38 << 1, 1]) + b"\xff"*5 + b"\x80"
        variant = root / "hevc-damaged-p.mp4"
        variant.write_bytes(damaged)
        result = subprocess.run([args.video, variant], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and result.stdout == ref[:4*stride]
    print("HEVC P pictures, fragmented MP4 and reference retention match")


def hevc_open_gops(root, args):
    for name, options in (("cra", "open-gop=1"), ("radl", "open-gop=0:radl=3")):
        movie = root / f"hevc-access-{name}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=128x96:rate=24",
            "-frames:v", "52", "-c:v", "libx265", "-tag:v", "hev1", "-x265-params",
            "log-level=error:pools=1:frame-threads=1:repeat-headers=1:keyint=12:min-keyint=12:"
            "log2-max-poc-lsb=5:bframes=3:b-adapt=0:scenecut=0:"+options, movie)
        ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
        assert run(args.video, movie) == ref
        run(args.video, "--check-hevc-retry", movie)
        data = movie.read_bytes()
        rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
        pts = [int(row["pts"]) for row in rows]
        nals = [hevc_nals(data, row) for row in rows]
        kinds = [next(kind for kind in ns if kind < 32) for ns in nals]
        assert {8, 9} <= set(kinds) if name == "cra" else {6, 7} <= set(kinds)
        order = sorted(pts)
        stride = 128*96*3//2
        for i, kind in enumerate(kinds):
            if i == 0 or kind not in (19, 20, 21):
                continue
            first = pts[i] if kind == 21 else min(pts[i:])
            assert run(args.video, "--seek-tick", str(pts[i]), movie) == ref[order.index(first)*stride:]
        if name != "cra":
            continue
        cra = kinds.index(21)
        assert min(pts[cra:]) < pts[cra]
        assert run(args.video, "--seek-tick", str(pts[cra]-1), movie) == ref
        fragment = root / "open-gop-fragmented.mp4"
        run(args.ffmpeg, "-v", "error", "-i", movie, "-c", "copy", "-tag:v", "hvc1",
            "-movflags", "+frag_keyframe+empty_moov+default_base_moof", fragment)
        assert run(args.video, fragment) == ref

        # A BLA_W_LP starts a new sequence even during continuous playback.
        # The pictures with RASL NAL types have no output after the splice.
        marked = bytearray(data)
        for i, kind in enumerate(kinds):
            if kind == 21:
                marked[nals[i][kind][0]] = 16 << 1
        bla = root / "broken-link.mp4"
        bla.write_bytes(marked)
        suppressed = {pts[i] for i, kind in enumerate(kinds) if kind in (8, 9)}
        wanted = b"".join(ref[j*stride:(j+1)*stride] for j, t in enumerate(order) if t not in suppressed)
        assert run(args.ffmpeg, "-v", "error", "-i", bla, "-fps_mode", "passthrough", "-f", "rawvideo", "-") == wanted
        assert run(args.video, bla) == wanted

        inband = empty_hevc_config(data)
        for ns in nals[1:]:
            for kind in (32, 33, 34):
                if kind in ns:
                    start, size = ns[kind]
                    inband[start:start+size] = bytes([38 << 1, 1])+b"\xff"*(size-3)+b"\x80"
        history = root / "warm-parameter-history.mp4"
        history.write_bytes(inband)
        assert run(args.video, "--warm-seek-tick", str(pts[cra]), history) == ref[order.index(pts[cra])*stride:]
        inband[nals[0][kinds[0]][0]] |= 128
        broken = root / "parameter-history.mp4"
        broken.write_bytes(inband)
        assert subprocess.run([args.video, broken], capture_output=True).returncode == INVALID_INPUT
        assert run(args.video, "--seek-tick", str(pts[cra]), broken) == ref[order.index(pts[cra])*stride:]
    print("HEVC open GOPs, CRA seeks, RADL output, broken links and parameter recovery match")


def hevc_unit(kind, header, body=b""):
    bits = align(header+"1")
    return escaped_nal(bytes([kind << 1, 1]), int(bits, 2).to_bytes(len(bits)//8, "big")+body)


def hevc_small_parameters(depth, width=16, height=16, across=False, dependent=False, wpp=False, sao=False):
    profile_id = 1 if depth == 8 else 2
    profile = f"{profile_id:08b}"+("0"*profile_id+"1").ljust(32, "0")+"1001"+"0"*44+f"{60:08b}"
    order = "0"+ue(5)+ue(0)*2
    vps = "000011"+"0"*6+"0001"+"1"*16+profile+order+"000000"+ue(0)+"00"
    sps = "00000001"+profile+ue(0)+ue(1)+ue(width)+ue(height)+"0"+ue(depth-8)+ue(depth-8)+ue(0)+order
    sps += ue(1)+ue(0)*2+ue(2)+ue(0)*2+f"00{int(sao)}0"+ue(0)+"1"+ue(2)+"00001"+"00011"+"1000"
    pps = ue(0)*2+str(int(dependent))+"100000"+ue(0)*2+se(0)+"000"+se(0)*2+"01100"+str(int(wpp))+str(int(across))+"001"+ue(0)+"00"
    return hevc_unit(32, vps)+hevc_unit(33, sps)+hevc_unit(34, pps)


def hevc_mux(root, args, name, data, timing="pts=N:dts=N"):
    annex = root / f"hevc-{name}.hevc"
    annex.write_bytes(data)
    movie = annex.with_suffix(".mp4")
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", "-tag:v", "hev1",
        "-bsf:v", f"setts={timing}:duration=1:time_base=1/24", "-video_track_timescale", "24", movie)
    return movie


def hevc_long_term(root, args):
    # Clause 9.3, QP 26. 06 77 codes an intra CU with no residual.
    # FE E0 codes one skipped CU using the only merge candidate and terminates.
    intra = bytes.fromhex("0677")
    stream = hevc_small_parameters(8)+hevc_unit(20, "10"+ue(0)+ue(2)+"1"+se(0), intra)

    def inter(poc, short, long, selected, offset, show=True, kind=1, inactive=()):
        rps = ue(len(short))+ue(0)
        prev = poc
        for ref in short:
            rps += ue(prev-ref-1)+"1"
            prev = ref
        from_sps = sum(index is not None for ref, index, full in long)
        rps += ue(from_sps)+ue(len(long)-from_sps)
        cycles = 0
        active = list(short)
        for i, (ref, index, full) in enumerate(long):
            used = ref not in inactive
            if used:
                active.append(ref)
            if i == from_sps:
                cycles = 0
            rps += (str(index) if index is not None else f"{ref%16:04b}{int(used)}")+str(int(full))
            if full:
                cycle = poc//16-ref//16
                rps += ue(cycle-cycles)
                cycles = cycle
        bi = len(selected) == 2
        header = "1"+ue(0)+ue(0 if bi else 1)+str(int(show))+f"{poc%16:04b}0"+rps+"00"
        if len(active) > 1:
            width = (len(active)-1).bit_length()
            header += "".join("1"+format(active.index(ref), f"0{width}b") for ref in selected)
        if bi:
            header += "1"
        header += ue(0)+se(0)+("10"+se(0)+se(offset))*len(selected)+ue(4)+se(0)
        return hevc_unit(kind, header, bytes.fromhex("fee0"))

    values = {0: 128, 1: 148}
    stream += inter(1, [], [(0, 0, False)], [0], 20, show=False)
    for poc in range(2, 35):
        short = [] if poc in (2, 17) else [poc-1]
        if poc < 17:
            first = poc % 2
            long = [(first, first, poc >= 15), (1-first, None, poc >= 15)]
        elif poc % 3 == 0:
            long = [(16, None, True), (1, None, True), (0, None, True)]
        else:
            long = [(0, 0, True), (16, None, True), (1, None, True)]
        inactive = (16,) if poc == 18 else ()
        sources = [ref for ref, _, _ in long if ref not in inactive]+short
        selected = [sources[poc % len(sources)]]
        if poc % 2 == 0:
            selected.append(sources[(poc+1) % len(sources)])
        offset = 40 if poc == 16 else poc % 7-3
        stream += inter(poc, short, long, selected, offset, inactive=inactive)
        values[poc] = (sum(values[ref] for ref in selected)+len(selected)//2)//len(selected)+offset
    assert len({values[0], values[1], values[16]}) == 3
    expected = b"".join(bytes([y])*256+bytes([128])*128 for poc, y in values.items() if poc != 1)
    movie = hevc_mux(root, args, "long-wraps", stream)
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-") == expected
    assert run(args.video, movie) == expected
    run(args.video, "--check-hevc-retry", movie)
    for name, short, long, ref in (("ambiguous", [], [(0, None, False)], 0),
                                   ("demoted", [16], [], 16), ("missing", [], [(10, None, True)], 10)):
        broken = hevc_mux(root, args, "long-"+name, stream+inter(35, short, long, [ref], 0))
        result = subprocess.run([args.video, broken], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and result.stdout == expected, name
    eos = escaped_nal(bytes([36 << 1, 1]), b"")
    unused_long = ue(0)*3+ue(1)+"000100"
    cra = hevc_unit(21, "10"+ue(0)+ue(2)+"101010"+unused_long+"0"+se(0), intra)
    splice = hevc_mux(root, args, "long-eos", stream+eos+cra+inter(4, [], [(1, 1, False)], [1], 0, kind=8)
                 +inter(6, [5], [], [5], 7), r"pts=N+eq(N\,35)-eq(N\,36):dts=N-1")
    trailing = bytes([128])*384+bytes([135])*256+bytes([128])*128
    assert run(args.video, splice) == expected+trailing
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", splice, "-fps_mode", "passthrough", "-f", "rawvideo", "-") == expected+trailing
    print("HEVC long-term prediction matches all three planes across two POC wraps")


def hevc_timing(root, args):
    def layer(general, within, low_delay, count, kinds, units):
        bits = "1"+ue(7) if general else "01"+ue(65535) if within else "00"+str(int(low_delay))
        if not low_delay or general or within:
            bits += ue(count-1)
        else:
            count = 1
        return bits+"".join(ue(2**32-2-i)+ue(i)+(ue(i)+ue(4999999) if units else "")+str(i % 2) for i in range(count))*kinds

    def buffers(nal, vcl, units, *layers):
        head = str(int(nal))+str(int(vcl))
        if nal or vcl:
            head += "1"+"11111111"+"10101"+"1"+"01010" if units else "0"
            head += "0110"+"1001"+("1111" if units else "")+"10111"+"01111"+"00101"
        return head+"".join(layer(*l, nal+vcl, units) for l in layers)

    profile = "00000001"+"01".ljust(32, "0")+"1001"+"0"*44+f"{60:08b}"+"01"+"0"*14+f"{30:08b}"
    order = "1"+(ue(1)+ue(0)*2)*2
    clock = "1"+f"{1001:032b}{30000:032b}"
    idr = hevc_unit(20, "10"+ue(0)+ue(2)+se(0), bytes.fromhex("0677"))
    layers = (True, True, False, 2), (False, False, False, 32)
    low = (False, True, False, 1), (False, False, True, 9)
    for name, set_, usage in (("none", "", buffers(False, False, False, *layers)), ("video", ue(0), buffers(True, False, False, *layers)),
                              ("both", ue(1)+ue(0)+buffers(True, True, True, *low), buffers(True, True, True, *layers)),
                              ("other", ue(1)+ue(0)+buffers(False, True, False, *layers), buffers(False, True, True, *low)),
                              ("too-many", "", buffers(True, False, False, (True, True, False, 33), low[0]))):
        vps = "000011"+"0"*6+"001"+"1"+"1"*16+profile+order+"000000"+ue(0)+(clock+"1"+ue(3)+set_ if set_ else "0")+"0"
        sps = "00000011"+profile+ue(0)+ue(1)+ue(16)*2+"0"+ue(0)*3+order+ue(1)+ue(0)*2+ue(2)+ue(0)*2+"0000"+ue(0)+"000"
        sps += "1"+"0"+"0"+"1"+"1010"+"1"+f"{2:08b}{2:08b}{9:08b}"+"0"+"000"+"0"+clock+"0"+"1"+usage+"1"+"000"+ue(0)*3+ue(15)*2+"0"
        pps = ue(0)*2+"0000000"+ue(0)*2+se(0)+"000"+se(0)*2+"0000"+"00"+"0"+"0"+"0"+"0"+ue(0)+"00"
        movie = hevc_mux(root, args, "timing-"+name, hevc_unit(32, vps)+hevc_unit(33, sps)+hevc_unit(34, pps)+idr)
        result = subprocess.run([args.video, movie], capture_output=True, timeout=90)
        if name == "too-many":
            assert result.returncode == INVALID_INPUT and not result.stdout, (name, result.returncode)
            continue
        assert result.returncode == 0 and result.stdout == bytes([128])*384, (name, result.returncode, len(result.stdout))
        assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-") == result.stdout, name
    print("HEVC buffer timing in the VPS and SPS does not change the picture")


def hevc_low_delay(root, args):
    seed = root / "hevc-low-delay-seed.hevc"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "color=gray:size=16x16:rate=24",
        "-frames:v", "1", "-c:v", "libx265", "-x265-params",
        "log-level=error:pools=1:frame-threads=1:ctu=16:min-cu-size=16:bframes=0:ref=4:"
        "temporal-mvp=0:wpp=0:no-sao=1:scenecut=0:keyint=200:log2-max-poc-lsb=8", "-f", "hevc", seed)

    def aligned_header(syntax):
        bits = align(syntax + "1")
        return int(bits, 2).to_bytes(len(bits)//8, "big")

    pps = ue(1)+ue(0)+"0000001"+ue(0)*2+se(0)+"000"+se(0)*2+"0010000001"+ue(0)+"00"
    data = bytearray(seed.read_bytes()) + escaped_nal(bytes([34 << 1, 1]), aligned_header(pps))
    for poc in (1, 2, 3):
        n = min(poc, 2)
        rps = ue(n)+ue(0)+(ue(0)+"1")*n
        remap = "" if n == 1 else "011"
        weights = ue(0 if n == 1 else 1)+se(0)
        for delta in ((0, 0) if n == 1 else (-1, 1)):
            weights += "10"+se(delta)+se(20 if n == 1 else 0)
        header = "1"+ue(1)+ue(0)+f"{poc:08b}"+"0"+rps+"0"+remap+"1"+str(int(poc == 3))+weights+ue(4)+se(0)
        # Clause 9.3 at QP 26, one merge candidate. FE E0 codes skip and termination.
        # 53 BD 80 selects explicit bi, zero L0 MVD, both MVP flags zero and no residual.
        # The slice's mvd_l1_zero_flag infers the omitted L1 difference.
        body = bytes.fromhex("53bd80" if poc == 3 else "fee0")
        data += escaped_nal(bytes([1 << 1, 1]), aligned_header(header)+body)
    annex = root / "hevc-low-delay.hevc"
    annex.write_bytes(data)
    movie = annex.with_suffix(".mp4")
    run(args.ffmpeg, "-v", "error", "-r", "24", "-i", annex, "-c", "copy", "-tag:v", "hev1",
        "-bsf:v", "setts=pts=N:dts=N:duration=1:time_base=1/24", "-video_track_timescale", "24", movie)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert len(ref) == 4*384 and run(args.video, movie) == ref
    for i, offset in enumerate((0, 20, 5, 16)):
        assert ref[i*384:(i+1)*384] == bytes([ref[0]+offset])*256 + ref[256:384]


def hevc_b_frames(root, args):
    for name, width, height, count, params in (
            ("pyramid", 318, 242, 48, "bframes=4:b-pyramid=1:ref=4:ctu=32:wpp=1:rd=5:rect=1:amp=1:log2-max-poc-lsb=4"),
            ("weighted", 192, 144, 36, "bframes=5:ref=4:ctu=32:weightb=1:weightp=1"),
            ("lossless", 144, 96, 18, "bframes=2:b-pyramid=0:ref=1:lossless=1:temporal-mvp=0:wpp=0")):
        movie = root / f"hevc-b-{name}.mp4"
        filters = ["-vf", "fade=in:0:24"] if name == "weighted" else []
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={width}x{height}:rate=24",
            "-frames:v", str(count), *filters, "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params",
            "log-level=error:pools=2:frame-threads=1:b-adapt=0:scenecut=0:open-gop=0:keyint=32:"+params, movie)
        ref = run(args.ffmpeg, "-v", "error", "-i", movie, "-fps_mode", "passthrough", "-pix_fmt", "yuv420p", "-f", "rawvideo", "-")
        assert len(ref) == count*width*height*3//2 and run(args.video, movie) == ref, name
        if name == "pyramid":
            rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
            frames = json.loads(run(args.ffprobe, "-v", "error", "-show_frames", "-show_entries",
                                    "frame=pict_type,pkt_pos", "-of", "json", movie))["frames"]
            b_positions = {int(f["pkt_pos"]) for f in frames if f["pict_type"] == "B"}
            data = movie.read_bytes()
            kinds = {kind for packet in rows if int(packet["pos"]) in b_positions for kind in hevc_nals(data, packet)}
            assert {0, 1} <= kinds, "fixture must contain both reference and non-reference B pictures"
            pts = [int(packet["pts"]) for packet in rows]
            assert pts != sorted(pts)
            run(args.video, "--check-hevc-retry", movie)
            fragment = root / "hevc-b-fragmented.mp4"
            run(args.ffmpeg, "-v", "error", "-i", movie, "-c", "copy", "-tag:v", "hev1",
                "-movflags", "+frag_keyframe+empty_moov+default_base_moof", fragment)
            for path in (movie, fragment):
                packets(path, args.ffprobe, args.packets)
                assert run(args.video, path) == ref
                if args.player:
                    assert run(args.player, "--media-engine", "native", "--probe", path).strip() == str(count).encode()
    print("HEVC B pictures, reference B pyramid and presentation order match")


def hevc_sample_depths(root, args):
    pictures = {}
    expected = {}
    for depth in (8, 9, 10):
        qp = -6*(depth-8)
        header = "10"+ue(0)+ue(2)+"1"+se(qp-26)
        pictures[depth] = hevc_small_parameters(depth)+hevc_unit(20, header, bytes.fromhex("f90fc92bcb63c0"))
        midpoint = 1 << (depth-1)
        size = (depth+7)//8
        expected[depth] = (midpoint+9).to_bytes(size, "little")*256+midpoint.to_bytes(size, "little")*128
        movie = hevc_mux(root, args, f"qp-min-{depth}", pictures[depth])
        assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-") == expected[depth]
        assert run(args.video, movie) == expected[depth]

    order = [10, 8, 9, 10]
    switch = hevc_mux(root, args, "depth-changes", b"".join(pictures[d] for d in order))
    assert run(args.video, switch) == b"".join(expected[d] for d in order)
    assert run(args.video, "--seek-tick", "2", switch) == expected[9]+expected[10]
    run(args.video, "--check-hevc-retry", switch)
    header = "1"+ue(0)+ue(1)+"100010"+ue(1)+ue(0)*2+"1"+ue(0)*2+"00"
    header += ue(0)+se(0)+"10"+se(0)*2+ue(4)+se(0)
    predicted = hevc_unit(1, header, bytes.fromhex("fee0"))
    valid = hevc_mux(root, args, "depth-reference-valid", pictures[10]+predicted)
    assert run(args.video, valid) == expected[10]*2
    broken = hevc_mux(root, args, "depth-reference", pictures[8]+hevc_small_parameters(10)+predicted)
    result = subprocess.run([args.video, broken], capture_output=True, timeout=90)
    assert result.returncode == INVALID_INPUT and result.stdout == expected[8]


def hevc_deblock_bands(root, args):
    width, height = 512, 256
    bodies = [bytes.fromhex("04f232037ca59c89610000000000008d80"),
              bytes.fromhex("04f722037ca59c89610000000000008d80")]
    for depth in (8, 9, 10):
        stream = bytearray(hevc_small_parameters(depth, width, height, across=True))
        for row in range(16):
            address = "" if row == 0 else f"{row*32:09b}"
            header = str(int(row == 0))+"0"+ue(0)+address+ue(2)+"1"+se(0)+str(int(row%3 != 1))
            stream += hevc_unit(20, header, bodies[row%2])
        movie = hevc_mux(root, args, f"deblock-bands-{depth}", stream)
        filtered = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
        raw = run(args.ffmpeg, "-v", "error", "-xerror", "-skip_loop_filter", "all", "-i", movie, "-f", "rawvideo", "-")
        stride = width*((depth+7)//8)
        assert len(filtered) == height*stride*3//2 and run(args.video, movie) == filtered
        for row in range(1, 16):
            edge = slice((16*row-3)*stride, (16*row+3)*stride)
            assert (filtered[edge] != raw[edge]) == (row%3 != 1)


def hevc_nine_bit_sao(root, args):
    width, height = 512, 288
    offsets = ((3, -2, 1), (-4, 2, -1))
    rows = (bytes.fromhex("4d2cb85dae4908cb15bfd26e32e0000000000000004240"),
            bytes.fromhex("52c25b3cf56484658adfe9371970000000000000002120"))
    stream = bytearray(hevc_small_parameters(9, width, height, sao=True))
    for y in range(height//16):
        address = "" if y == 0 else f"{y*(width//16):010b}"
        header = str(int(y == 0))+"0"+ue(0)+address+ue(2)+"111"+se(0)
        stream += hevc_unit(20, header, rows[y%2])
    movie = hevc_mux(root, args, "nine-bit-sao", stream)
    expected = bytearray()
    for k, sub in enumerate((1, 2, 2)):
        for y in range(height//16):
            sample = (256+offsets[y%2][k]).to_bytes(2, "little")
            expected.extend(sample*(width//sub)*(16//sub))
    assert run(args.video, movie) == expected
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-") == expected


def hevc_main10(root, args):
    common = "log-level=error:pools=2:frame-threads=1:b-adapt=0:scenecut=0:ctu=32:"
    raw = root / "main10.yuv"
    w, h, n = 128, 96, 12
    samples = array("H", ((7*x+11*y+5*t+211*k) & 1023 for t in range(n)
                          for k, sub in ((0, 1), (1, 2), (2, 2))
                          for y in range(h//sub) for x in range(w//sub)))
    source = samples.tobytes()
    raw.write_bytes(source)
    lossless = root / "main10-lossless.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "rawvideo", "-pixel_format", "yuv420p10le", "-video_size", f"{w}x{h}",
        "-i", raw, "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params", common+"lossless=1:bframes=3", lossless)
    assert run(args.video, lossless) == source
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", lossless, "-f", "rawvideo", "-") == source

    movie = root / "main10-open.mp4"
    width, height = 530, 290
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={width}x{height}:rate=24", "-frames:v", "40",
        "-vf", "format=yuv420p10le,fade=in:0:26", "-c:v", "libx265", "-tag:v", "hev1", "-x265-params",
        common+"wpp=1:open-gop=1:repeat-headers=1:keyint=12:min-keyint=12:bframes=3:ref=4:weightb=1:weightp=1:tskip=1", movie)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    frame_bytes = width*height*3
    assert len(ref) == 40*frame_bytes and run(args.video, movie) == ref
    rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    pts = sorted(int(row["pts"]) for row in rows)
    keys = [int(row["pts"]) for row in rows if "K" in row["flags"]]
    assert len(keys) >= 3
    for key in keys[1:]:
        assert run(args.video, "--seek-tick", str(key), movie) == ref[pts.index(key)*frame_bytes:]
    fragment = root / "main10-fragmented.mp4"
    run(args.ffmpeg, "-v", "error", "-i", movie, "-c", "copy", "-tag:v", "hvc1",
        "-movflags", "+frag_keyframe+empty_moov+default_base_moof", fragment)
    assert run(args.video, fragment) == ref
    print("HEVC Main 10 lossless samples, filtered I/P/B pictures and random access match")


def hevc_slice_boundaries(root, args):
    def segment(address, kind, tail, body, across, *, poc=0, prior=False, show=True):
        header = str(int(address == 0))
        if poc == 0:
            header += str(int(prior))
        header += ue(0)+("" if address == 0 else "0"+f"{address:03b}")
        header += ue(kind)+str(int(show))
        if poc:
            header += f"{poc:04b}0"+ue(poc)+ue(0)+(ue(0)+"1")*poc+ue(0)*2+"0"
        return hevc_unit(1 if poc else 20, header+tail+str(int(across)), bytes.fromhex(body))

    parameters = hevc_small_parameters(8, 48, 32, across=True, dependent=True)
    def intra(i, **fields):
        return segment(i, 2, se(0), "0677", i % 2, **fields)

    idr = [intra(i) for i in range(6)]
    mixed = bytearray()
    for poc in (1, 2):
        for i in range(6):
            kind = (i+poc) % 3
            if kind == 2:
                mixed += intra(i, poc=poc)
                continue
            lists = 2-kind
            tail = "0"
            if poc == 2:
                tail += ("1"+str(i%2))*lists
            tail += "1" if kind == 0 else ""
            tail += ue(0)+se(0)+("10"+se(0)+se(4*i-8))*lists+ue(4)+se(0)
            mixed += segment(i, kind, tail, "fee0", i%2, poc=poc)
    # With WPP off a slice can continue from the last CTU of one row to the
    # first CTU of the next. FE B8 codes two skips with a shared CABAC state.
    for i in (0, 1, 2, 4, 5):
        tail = "00"+ue(0)+se(0)+"10"+se(0)+se(4*i)+ue(4)+se(0)
        mixed += segment(i, 1, tail, "feb8" if i == 2 else "fee0", False, poc=3)
    movie = hevc_mux(root, args, "mid-row-mixed", parameters+b"".join(idr)+mixed)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
    assert len(ref) == 4*48*32*3//2 and len(set(ref)) >= 4 and run(args.video, movie) == ref
    run(args.video, "--check-hevc-retry", movie)

    for name, slices in (("gap", idr[:2]+idr[3:]), ("overlap", idr[:3]+idr[2:]),
                         ("incomplete", idr[:-1]), ("address", idr[:-1]+[intra(7)]),
                         ("output", idr[:-1]+[intra(5, show=False)]),
                         ("prior", idr[:-1]+[intra(5, prior=True)])):
        bad = hevc_mux(root, args, "slice-"+name, parameters+b"".join(slices))
        result = subprocess.run([args.video, bad], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and not result.stdout, name

    # Dependent slice segments go on with the contexts of the block before them, so the same block
    # has other bytes in the first and in the second one.
    def dependent(address, body="0966", prior=False):
        return hevc_unit(20, "0"+str(int(prior))+ue(0)+"1"+f"{address:03b}", bytes.fromhex(body))
    movie = hevc_mux(root, args, "dependent", parameters+b"".join(idr[:4])+dependent(4)+dependent(5, "095e"))
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
    assert len(ref) == 48*32*3//2 and run(args.video, movie) == ref
    for name, slices in (("gap", idr[:4]+[dependent(5)]), ("overlap", idr[:5]+[dependent(4), dependent(5, "095e")]),
                         ("incomplete", idr[:4]+[dependent(4)]), ("address", idr[:5]+[dependent(5), dependent(6, "095e")]),
                         ("prior", idr[:5]+[dependent(5, prior=True)])):
        bad = hevc_mux(root, args, "dependent-"+name, parameters+b"".join(slices))
        result = subprocess.run([args.video, bad], capture_output=True, timeout=90)
        assert result.returncode == INVALID_INPUT and not result.stdout, name

    # WPP permits mid-row starts only when the slice also ends in that row.
    wpp = hevc_small_parameters(8, 48, 32, wpp=True)
    def row(address, cross=False):
        header = str(int(address == 0))+"0"+ue(0)+("" if address == 0 else f"{address:03b}")+ue(2)+"1"+se(0)
        if cross:
            return hevc_unit(20, header+ue(1)+ue(0)+"1", bytes.fromhex("06750677"))
        return hevc_unit(20, header+ue(0), bytes.fromhex("0677"))
    good = hevc_mux(root, args, "wpp-mid-row", wpp+b"".join(row(i) for i in range(6)))
    plain = bytes([128])*(48*32*3//2)
    assert run(args.video, good) == plain
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", good, "-f", "rawvideo", "-") == plain
    nine = hevc_mux(root, args, "wpp-mid-row-9", hevc_small_parameters(9, 48, 32, wpp=True)
                    +b"".join(row(i) for i in range(6)))
    words = bytes([0, 1])*(48*32*3//2)
    assert run(args.video, nine) == words
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", nine, "-f", "rawvideo", "-") == words
    bad = hevc_mux(root, args, "wpp-mid-row-cross", wpp+b"".join(row(i, i == 2) for i in (0, 1, 2, 4, 5)))
    result = subprocess.run([args.video, bad], capture_output=True, timeout=90)
    assert result.returncode == INVALID_INPUT and not result.stdout


def hevc_parallel_midrow(root, args):
    w, h = 320, 288
    body = bytes.fromhex("0504c43c96c8a580")+bytes(54)+bytes.fromhex("0131")
    seed = hevc_small_parameters(9, w, h)+hevc_unit(20, "10"+ue(0)+ue(2)+"1"+se(0), body)
    starts = (0, 73, 149, 217, 293)
    offsets = (1, 5, -4, 8, -7)
    payloads = ("c800de80", "cd3840c0", "c9d24840", "db104440", "cd385bc0")
    def part(address, poc, delta, data):
        header = str(int(address == 0))+ue(0)+("" if address == 0 else f"{address:09b}")+ue(1)+"1"
        rps = "0"+ue(1)+ue(0)+ue(0)+"1"+ue(0)*2+"00"
        weights = ue(0)+se(0)+"10"+se(0)+se(delta)
        return hevc_unit(1, header+f"{poc:04b}"+rps+weights+ue(4)+se(0), bytes.fromhex(data))
    slices = [part(a, 1, d, b) for a, d, b in zip(starts, offsets, payloads)]
    single = part(0, 2, 0, "c800000f98")
    movie = hevc_mux(root, args, "parallel-midrow", seed+b"".join(slices)+single)
    flat = array("H", [256])*(w*h*3//2)
    striped = flat[:]
    for y in range(h):
        for x in range(w):
            ctu = (y//16)*20+x//16
            striped[y*w+x] += 2*offsets[sum(ctu >= a for a in starts)-1]
    expected = flat.tobytes()+striped.tobytes()*2
    assert run(args.video, movie) == expected
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-") == expected
    run(args.video, "--check-hevc-retry", movie)
    for shift in (-1, 1):
        invalid = slices[:]
        invalid[2] = part(starts[2]+shift, 1, offsets[2], payloads[2])
        bad = hevc_mux(root, args, f"parallel-boundary-{shift}", seed+b"".join(invalid))
        rejected = subprocess.run([args.video, bad], capture_output=True, timeout=90)
        assert rejected.returncode == INVALID_INPUT and rejected.stdout == flat.tobytes()


CABAC_RANGES = bytes.fromhex(
    "80b0d0f080a7c5e3809ebbd87b96b2cd748ea9c36f87a0b9698098af647a90a65f74899e5a6e829655687b8e516375874d5e6f804959697a"
    "4555647442505f6e3e4c5a683b4856633845515e35414d59333e4955303b45502e38424c2b353f4829323b4527303841252d363e232b333b"
    "2129303820272e351e252b321d2329301b21272d1a1f252b181e2329171c2127161b2025151a1e2314181d2113171b1f12161a1e1115191c"
    "1014171b0f1316190e1215180e1114170d1013160c0f12150c0e11140b0e10130b0d0f120a0c0f110a0c0e10090b0d0f090b0c0e080a0c0e"
    "08090b0d07090b0c07090a0c07080a0b0608090b0607090a0607080902020202")
CABAC_LESS = bytes.fromhex("000001020204040506070809090b0b0c0d0d0f0f101012121313151516161718"
    "18191a1a1b1b1c1d1d1e1e1e1f2020212121222223232324242425252526263f")


class CabacWriter:
    def __init__(self, qp, values):
        self.low, self.range, self.first, self.waiting, self.bits, self.contexts = 0, 510, True, 0, [], {}
        for name, value in values.items():
            pre = min(126, max(1, ((((value >> 4)*5-45)*qp) >> 4)+(value & 15)*8-16))
            self.contexts[name] = [63-pre, 0] if pre < 64 else [pre-64, 1]

    def put(self, bit):
        if self.first:
            self.first = False
        else:
            self.bits.append(bit)
        self.bits += [1-bit]*self.waiting
        self.waiting = 0

    def shift(self):
        while self.range < 256:
            self.step()
            self.range *= 2

    def step(self):
        if self.low >= 512:
            self.put(1)
            self.low -= 512
        elif self.low < 256:
            self.put(0)
        else:
            self.low -= 256
            self.waiting += 1
        self.low *= 2

    def bin(self, name, value):
        context = self.contexts[name]
        less = CABAC_RANGES[4*context[0]+((self.range >> 6) & 3)]
        self.range -= less
        if value != context[1]:
            self.low += self.range
            self.range = less
            if context[0] == 0:
                context[1] = 1-context[1]
            context[0] = CABAC_LESS[context[0]]
        else:
            context[0] = min(62, context[0]+1)
        self.shift()

    def raw(self, value, count):
        for i in reversed(range(count)):
            self.low = 2*self.low+((value >> i) & 1)*self.range
            if self.low >= 1024:
                self.put(1)
                self.low -= 1024
            elif self.low < 512:
                self.put(0)
            else:
                self.low -= 512
                self.waiting += 1

    def end(self, value):
        self.range -= 2
        if value:
            self.low += self.range
            self.range = 2
            self.shift()
            self.put(self.low >> 9)
            self.bits += [(self.low >> 8) & 1, 1]
        else:
            self.shift()

    def data(self):
        bits = align("".join(map(str, self.bits)))
        return int(bits, 2).to_bytes(len(bits)//8, "big")


HEVC_INTRA = {"merge-sao": 153, "sao": 200, "part": 184, "mode": 184, "chroma": 63, "cb": 94, "y": 141}


def hevc_flat_block(coder, mode):
    coder.bin("part", 1)
    coder.bin("mode", 1)
    coder.raw(mode, 1)
    if mode:
        coder.raw(0, 1)
    for name in ("chroma", "cb", "cb", "y"):
        coder.bin(name, 0)


def hevc_midrow_chain(root, args):
    chance = random.Random(5)
    w, h = 1280, 720
    cols, total = w//16, w*h//256
    coder = CabacWriter(26, HEVC_INTRA)
    for i in range(total):
        hevc_flat_block(coder, 0)
        coder.end(i+1 == total)
    # FFmpeg 8.1 applies SAO wrongly between slices whose loop filter flags differ. Our output for
    # that case was compared with Apple's hardware decoder, so keep its checksum.
    for depth, across, digest in ((9, True, None), (10, None, "60dbd06b5aa474688d6a884576caca46b071bedfbb87e3a7da1cbfca721d68d4")):
        stream = hevc_small_parameters(depth, w, h, across=True, sao=True)
        stream += hevc_unit(20, "10"+ue(0)+ue(2)+"1"+"00"+se(0)+"1", coder.data())
        for poc in range(1, 13):
            starts = [0]+sorted(chance.sample(range(1, total), chance.choice((0, 1, 4, 9))))
            for first, end in zip(starts, starts[1:]+[total]):
                stream += hevc_midrow_slice(chance, across, cols, poc, first, end)
        movie = hevc_mux(root, args, f"midrow-chain-{depth}", stream)
        output = run(args.video, movie)
        assert len(output) == 13*w*h*3, depth
        if digest:
            assert hashlib.sha256(output).hexdigest() == digest, depth
        else:
            assert output == run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-"), depth
        run(args.video, "--check-hevc-retry", movie)
    print("HEVC chains with slices that start inside a CTB row are right")


def hevc_midrow_slice(chance, across, cols, poc, first, end):
    across = chance.random() < .5 if across is None else across
    sao = chance.random() < .7
    intra = first > 0 and chance.random() < .3
    coder = CabacWriter(26, HEVC_INTRA if intra else {"merge-sao": 153, "sao": 185, "skip0": 197, "skip1": 185, "skip2": 201, "intra": 149,
        "part": 154, "merge": 110, "mvp": 168, "moves": 140, "far": 198, "root": 79})
    skipped = {}
    for i in range(first, end):
        left, top = i > first and i % cols > 0, i-cols >= first
        if sao:
            merged = False
            for near in (left, top):
                if near and not merged:
                    merged = chance.random() < .3
                    coder.bin("merge-sao", int(merged))
            if not merged:
                kind = chance.choice((0, 1, 2))
                coder.bin("sao", int(kind > 0))
                if kind:
                    coder.raw(kind-1, 1)
                    offsets = [chance.randrange(4) for _ in range(4)]
                    for offset in offsets:
                        coder.raw((2 << offset)-2, offset+1)
                    if kind == 1:
                        for offset in offsets:
                            if offset:
                                coder.raw(chance.randrange(2), 1)
                        coder.raw(chance.randrange(4, 12), 5)
                    else:
                        coder.raw(chance.randrange(4), 2)
        if intra:
            hevc_flat_block(coder, chance.randrange(2))
            coder.end(i+1 == end)
            continue
        skipped[i] = chance.random() < .6
        coder.bin(f"skip{int(left and skipped[i-1])+int(top and skipped[i-cols])}", int(skipped[i]))
        if not skipped[i]:
            coder.bin("intra", 0)
            coder.bin("part", 1)
            coder.bin("merge", 0)
            move = [chance.choice((0, 0, 1, -1, 3, -6, 40, -40)) for _ in range(2)]
            for value in move:
                coder.bin("moves", int(value != 0))
            for value in move:
                if value:
                    coder.bin("far", int(abs(value) > 1))
            for value in move:
                if abs(value) > 1:
                    rest, order = abs(value)-2, 1
                    while rest >= 1 << order:
                        coder.raw(1, 1)
                        rest -= 1 << order
                        order += 1
                    coder.raw(rest, order+1)
                if value:
                    coder.raw(int(value < 0), 1)
            coder.bin("mvp", chance.randrange(2))
            coder.bin("root", 0)
        coder.end(i+1 == end)
    header = str(int(first == 0))+ue(0)+("" if first == 0 else f"{first:012b}")+ue(2 if intra else 1)+"1"
    header += f"{poc:04b}"+"0"+ue(1)+ue(0)+ue(0)+"1"+ue(0)*2+"1"+f"{int(sao)}0"
    if not intra:
        header += "0"+ue(0)+se(0)+"10"+se(0)+se(chance.randrange(-9, 10))+ue(4)
    header += se(0)+str(int(across))
    return hevc_unit(1, header, coder.data())


def hevc_wavefront_retry(root, args):
    w, h = 512, 256
    intra = [bytes.fromhex(row) for row in (
        "0504c43c96c8a580000000000003c2", "06a725b2296000000000000017f0", "0a5997fa0000000000000047c0",
        "0ca6d00000000000000043c0", "0e20000000000000001110", "0000000000000000029e", "00000000000000003ba0",
        "00000000000000037e", "000000000000002ba0", "000000000000012d", "000000000000075c", "0000000000001c70",
        "00000000000065c0", "00000000000127", "00000000000362", "000000000008e8")]
    inter = [bytes.fromhex(row) for row in
             "c821e0 039e 04fc 05ac 0714 0858 09d8 0b28 0db8 0fb8 1270 14d0 1790 1a50 1cf0 20e0".split()]
    def slice_unit(kind, header, rows):
        offsets = [len(escaped_nal(b"", row)[4:])-1 for row in rows[:-1]]
        width = max(offsets).bit_length()
        header += ue(len(offsets))+ue(width-1)+"".join(f"{offset:0{width}b}" for offset in offsets)
        return hevc_unit(kind, header, b"".join(rows))

    stream = hevc_small_parameters(9, w, h, wpp=True)+slice_unit(20, "10"+ue(0)+ue(2)+"1"+se(0), intra)
    rps = "0"+ue(1)+ue(0)+ue(0)+"1"+ue(0)*2+"00"
    for poc in range(1, 7):
        weights = ue(0)+se(0)+"10"+se(0)+se(1)
        stream += slice_unit(1, "1"+ue(0)+ue(1)+"1"+f"{poc:04b}"+rps+weights+ue(4)+se(0), inter)
    movie = hevc_mux(root, args, "wavefront-retry", stream)
    expected = b"".join((array("H", [256+2*poc])*(w*h)+array("H", [256])*(w*h//2)).tobytes() for poc in range(7))
    assert run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-") == expected
    assert run(args.video, movie) == expected

    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    damaged = bytearray(movie.read_bytes())
    for packet, (row, tail) in zip(packets[1:], ((0, False), (1, False), (8, False), (11, True), (15, True))):
        start, size = hevc_nals(damaged, packet)[1]
        payload = start+size-sum(map(len, inter))
        assert damaged[payload:start+size] == b"".join(inter)
        pos = payload+sum(map(len, inter[:row]))
        if tail:
            damaged[pos+len(inter[row])-1] = 0
        else:
            damaged[pos:pos+2] = bytes.fromhex("ffff")
    bad = root / "wavefront-damaged.mp4"
    bad.write_bytes(damaged)
    run(args.video, "--check-hevc-row-retry", movie, bad)


def hevc_frame_parallel(root, args):
    sections = []
    for ctu, count in ((32, 3), (64, 7)):
        path = root / f"idr-{ctu}.hevc"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=512x288:rate=24",
            "-frames:v", str(count), "-c:v", "libx265", "-x265-params",
            f"log-level=error:pools=2:frame-threads=1:ctu={ctu}:keyint=1:repeat-headers=1", "-f", "hevc", path)
        sections.append(path.read_bytes())
    movie = hevc_mux(root, args, "parallel-idr", b"".join(sections))
    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    data = empty_hevc_config(movie.read_bytes())
    for i, packet in enumerate(packets):
        nals = hevc_nals(data, packet)
        assert 20 in nals and {32, 33, 34} <= nals.keys()
        if i not in (0, 3):
            for kind in (32, 33, 34):
                at, size = nals[kind]
                data[at:at+size] = bytes([38 << 1, 1])+b"\xff"*(size-3)+b"\x80"
    movie.write_bytes(data)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
    stride = 512*288*3//2
    assert len(ref) == len(packets)*stride and run(args.video, movie) == ref
    for i in (0, 3, 7):
        assert run(args.video, "--mid-seek-tick", str(packets[i]["pts"]), movie) == ref[i*stride:]
    sparse = bytearray(data)
    table = bytes.fromhex("00000018") + b"stss" + bytes.fromhex("00000000 00000002 00000001 00000007")
    pos = sparse.index(b"mdat")-4
    pos += int.from_bytes(sparse[pos:pos+4], "big")
    for tag in (b"moov", b"trak", b"mdia", b"minf", b"stbl"):
        start = sparse.index(tag, pos)-4
        length = int.from_bytes(sparse[start:start+4], "big")
        end = start+length
        sparse[start:start+4] = (length+len(table)).to_bytes(4, "big")
        pos = start+8
    assert b"stss" not in sparse[pos:end]
    sparse[end:end] = table
    sparse_movie = root / "parallel-inband-update.mp4"
    sparse_movie.write_bytes(sparse)
    assert run(args.video, sparse_movie) == ref
    at, size = hevc_nals(data, packets[3])[20]
    tail = at+size-1
    while data[tail] == 0:
        tail -= 1
    data[tail] = 0
    movie.write_bytes(data)
    result = subprocess.run([args.video, movie], capture_output=True, timeout=90)
    assert result.returncode == INVALID_INPUT and result.stdout == ref[:3*stride]

    movie = root / "parallel-gops.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=512x288:rate=24",
        "-frames:v", "41", "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params",
        "log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:repeat-headers=0:"
        "keyint=16:min-keyint=16:open-gop=0:scenecut=0:bframes=3:b-adapt=0", movie)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert len(ref) == 41*stride and run(args.video, movie) == ref
    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    key = next(int(row["pts"]) for row in packets[1:] if "K" in row["flags"])
    index = sorted(int(row["pts"]) for row in packets).index(key)
    assert run(args.video, "--mid-seek-tick", str(key), movie) == ref[index*stride:]
    if args.player:
        assert run(args.player, "--media-engine", "native", "--probe", movie).strip() == b"41"
    print("HEVC frame lookahead matches parameter changes, seeks, error boundaries and reordered closed GOPs")


def hevc_paired_b(root, args):
    movie = root / "paired-b.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=512x288:rate=24",
        "-frames:v", "33", "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params",
        "log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:keyint=90:scenecut=0:"
        "bframes=3:b-adapt=0:b-pyramid=0:open-gop=0", movie)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert len(ref) == 33*512*288*3//2 and run(args.video, movie) == ref
    if args.player:
        assert run(args.player, "--media-engine", "native", "--probe", movie).strip() == b"33"
    original = movie.read_bytes()
    rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    slices = [next(nal for nal in hevc_packet_nals(original, row) if nal[0] < 32) for row in rows]
    def check(path):
        return tuple(map(int, run(args.video, "--check-hevc-pairs", path).split()))
    pairs, end, error, workers = check(movie)
    assert (end, error) == (33, 0)
    if workers > 1:
        assert pairs == 8, pairs
    assert run(args.video, "--mid-seek-tick", "0", movie) == ref
    first = next(i for i in range(len(rows)-1) if slices[i][0] == slices[i+1][0] == 0)
    data = bytearray(original)
    data[slices[first+1][1]] = 1 << 1
    marked = root / "paired-b-reference.mp4"
    marked.write_bytes(data)
    assert run(args.video, marked) == ref
    assert check(marked)[:3] == (max(0, pairs-1), 33, 0)
    for i in (first, first+1, first+4, first+5):
        data = bytearray(original); _, at, size = slices[i]
        stop = at+size-1
        while data[stop] == 0:
            stop -= 1
        data[stop] = 0
        damaged = root / f"pair-bad-{i}.mp4"
        damaged.write_bytes(data)
        assert check(damaged)[1:3] == (i, -INVALID_INPUT)
    print("HEVC B-picture pairs match serial publication, error position and FFmpeg presentation")


def hevc_dependent_groups(root, args):
    movie = root / "dependent-hd.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=1282x722:rate=24",
        "-frames:v", "25", "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params",
        "log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:keyint=90:scenecut=0:"
        "bframes=4:b-adapt=0:b-pyramid=1:open-gop=0", movie)

    def check(path):
        return tuple(map(int, run(args.video, "--check-hevc-groups", path).split()))

    grouped, count, error, workers = check(movie)
    assert (count, error) == (25, 0)
    if workers >= 4:
        assert grouped >= 7, grouped
        resumed, restarted, stopped = [tuple(map(int, line.split())) for line in
                            run(args.video, "--check-hevc-group-lifetime", movie).splitlines()]
        assert resumed[0] > 0 and resumed[1:] == (25, 0, workers), resumed
        assert restarted[0] > grouped and restarted[1:] == (25, 0, workers), restarted
        assert stopped[0] == 1 and 0 < stopped[1] < count and stopped[2:] == (0, workers), stopped
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    assert run(args.video, movie) == ref
    assert run(args.video, "--group-seek-tick", "0", movie) == ref
    original = movie.read_bytes()
    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    slices = [next(nal for nal in hevc_packet_nals(original, row) if nal[0] < 32) for row in packets]
    for kind in (0, 1):
        index = next(i for i in range(6, 15) if slices[i][0] == kind)
        _, start, size = slices[index]
        data = bytearray(original)
        stop = start + size - 1
        while data[stop] == 0:
            stop -= 1
        data[stop] = 0
        damaged = root / f"dependent-bad-{kind}.mp4"
        damaged.write_bytes(data)
        assert check(damaged)[1:3] == (index, -INVALID_INPUT)
    print("HEVC dependent picture batches match serial output, error positions and FFmpeg after a seek")


def hevc_worker_transitions(root, args):
    sections = []
    for slices in (1, 6):
        annex = root / f"workers-{slices}.hevc"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=512x288:rate=24", "-frames:v", "5",
            "-c:v", "libx265", "-x265-params", f"log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:slices={slices}:"
            "repeat-headers=1:bframes=0:keyint=24:open-gop=0:scenecut=0", "-f", "hevc", annex)
        sections.append(annex.read_bytes())
    movie = hevc_mux(root, args, "worker-transitions", sections[0]+sections[1]+sections[0])
    data = movie.read_bytes()
    packets = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    assert [hevc_slice_count(data, packet) for packet in packets] == [1]*5+[6]*5+[1]*5
    expected = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-f", "rawvideo", "-")
    assert len(expected) == 15*512*288*3//2 and run(args.video, movie) == expected
    run(args.video, "--check-hevc-retry", movie)


def hevc_wavefront_slices(root, args, fmt, slices):
    movie = root / f"hevc-slices-{slices}-{fmt}.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=318x242:rate=24", "-frames:v", "26",
        "-pix_fmt", fmt, "-c:v", "libx265", "-tag:v", "hev1", "-x265-params",
        f"log-level=error:pools=2:frame-threads=1:ctu=32:wpp=1:slices={slices}:keyint=12:min-keyint=12:"
        "open-gop=1:scenecut=0:bframes=3:b-adapt=0:ref=4:weightb=1:repeat-headers=1", movie)
    ref = run(args.ffmpeg, "-v", "error", "-xerror", "-i", movie, "-fps_mode", "passthrough", "-f", "rawvideo", "-")
    frame = 318*242*3//2*(1 if fmt == "yuv420p" else 2)
    assert len(ref) == 26*frame and run(args.video, movie) == ref
    rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    data = movie.read_bytes()
    assert all(hevc_slice_count(data, row) == slices for row in rows)
    key = next(int(row["pts"]) for row in rows[1:] if "K" in row["flags"])
    index = sorted(int(row["pts"]) for row in rows).index(key)
    assert run(args.video, "--seek-tick", str(key), movie) == ref[index*frame:]
    run(args.video, "--check-hevc-retry", movie)


def hevc_slice_hashes(root, args, fmt):
    # Read the encoder's decoded-picture-hash SEI for each coded plane. Use
    # uncropped dimensions so its input and the playback probe cover identical samples.
    w, h, slices = (176, 176, 5) if fmt == "yuv420p" else (408, 264, 6)
    movie = root / f"hevc-slice-hashes-{fmt}.mp4"
    run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={w}x{h}:rate=24", "-frames:v", "39",
        "-pix_fmt", fmt, "-c:v", "libx265", "-tag:v", "hvc1", "-x265-params",
        f"log-level=error:pools=2:frame-threads=1:ctu=16:slices={slices}:wpp=1:hash=1:"
        "bframes=4:b-adapt=0:ref=3:open-gop=1:keyint=18:scenecut=0", movie)
    rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
    data = movie.read_bytes()
    pixels = run(args.video, movie)
    y = w*h*(1 if fmt == "yuv420p" else 2)
    assert len(rows) == 39 and len(pixels) == len(rows)*y*3//2
    pos = 0
    for row in sorted(rows, key=lambda row: int(row["pts"])):
        start, size = hevc_nals(data, row)[40]
        payload = data[start+2:start+size].replace(bytes.fromhex("000003"), bytes.fromhex("0000"))
        assert len(payload) == 52 and payload[:3] == bytes([132, 49, 0]) and payload[-1] == 128
        for k, n in enumerate((y, y//4, y//4)):
            assert hashlib.md5(pixels[pos:pos+n]).digest() == payload[3+16*k:19+16*k], (fmt, row["pts"], k)
            pos += n


def hevc_moving_bands(root, args):
    w, h = 1280, 720
    for name, fmt, options in (("both", "yuv420p", "ctu=16"), ("sao", "yuv420p10le", "ctu=16:no-deblock=1"),
                               ("deblock", "yuv420p", "ctu=32:no-sao=1"), ("bypass", "yuv420p", "ctu=32:cu-lossless=1:rd=4:crf=12"),
                               ("slices", "yuv420p", "ctu=16:slices=5"), ("slices-ten", "yuv420p10le", "ctu=32:slices=4:ref=4:weightb=1")):
        movie = root / f"hevc-band-{name}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={w}x{h}:rate=24,noise=alls=12:allf=t",
            "-vf", f"rotate=0.02*t,format={fmt}", "-frames:v", "14", "-c:v", "libx265", "-preset", "fast", "-tag:v", "hvc1",
            "-x265-params", "log-level=error:pools=2:frame-threads=1:hash=1:bframes=3:"
            f"{'wpp=1' if 'slices' in options else 'slices=1:no-wpp=1'}:keyint=60:open-gop=0:scenecut=0:{options}", movie)
        rows = json.loads(run(args.ffprobe, "-v", "error", "-show_packets", "-of", "json", movie))["packets"]
        data = movie.read_bytes(); pixels = run(args.video, movie)
        y = w*h*(2 if fmt.endswith("10le") else 1); pos = 0
        assert len(rows) == 14 and len(pixels) == len(rows)*y*3//2
        for row in sorted(rows, key=lambda row: int(row["pts"])):
            start, size = hevc_nals(data, row)[40]
            payload = data[start+2:start+size].replace(bytes.fromhex("000003"), bytes.fromhex("0000"))
            assert payload[:3] == bytes([132, 49, 0])
            for k, n in enumerate((y, y//4, y//4)):
                assert hashlib.md5(pixels[pos:pos+n]).digest() == payload[3+16*k:19+16*k], (name, row["pts"], k)
                pos += n
    print("HEVC chains with moving bands match the encoder's picture hashes")


def hevc_pictures(root, args):
    hevc_slice_boundaries(root, args)
    hevc_moving_bands(root, args)
    hevc_parallel_midrow(root, args)
    hevc_midrow_chain(root, args)
    hevc_wavefront_retry(root, args)
    hevc_sample_depths(root, args)
    hevc_nine_bit_sao(root, args)
    hevc_deblock_bands(root, args)
    hevc_long_term(root, args)
    hevc_timing(root, args)
    if b"libx265" not in run(args.ffmpeg, "-hide_banner", "-encoders"):
        return
    hevc_reference_cycle(root, args)
    hevc_worker_transitions(root, args)
    hevc_frame_parallel(root, args)
    hevc_paired_b(root, args)
    hevc_dependent_groups(root, args)
    hevc_p_frames(root, args)
    hevc_b_frames(root, args)
    hevc_low_delay(root, args)
    hevc_open_gops(root, args)

    for name, width, height, options in (("wavefront", 526, 290, "keyint=1:ctu=64:wpp=1:tu-intra-depth=3:tskip=1"),
                                         ("wavefront-ip", 520, 264, "keyint=60:bframes=0:ctu=64:wpp=1"),
                                         ("lossless", 136, 80, "keyint=1:lossless=1:wpp=0"),
                                         ("unfiltered", 96, 64, "keyint=1:ctu=16:wpp=0:no-sao=1:no-deblock=1")):
        path = root / f"hevc-{name}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"testsrc2=size={width}x{height}:rate=24",
            "-frames:v", "6", "-c:v", "libx265", "-tag:v", "hev1", "-x265-params",
            "log-level=error:pools=2:frame-threads=1:repeat-headers=1:"+options, path)
        expected = run(args.ffmpeg, "-v", "error", "-i", path, "-pix_fmt", "yuv420p", "-f", "rawvideo", "-")
        assert len(expected) == 6*width*height*3//2
        movies = [path]
        if name == "wavefront":
            hevc_variants(path, root, args, expected)
            fragment = root / "hevc-intra-fragmented.mp4"
            run(args.ffmpeg, "-v", "error", "-i", path, "-c", "copy", "-tag:v", "hvc1",
                "-movflags", "+frag_keyframe+empty_moov+default_base_moof", fragment)
            movies.append(fragment)
        for movie in movies:
            packets(movie, args.ffprobe, args.packets)
            assert run(args.video, movie) == expected, f"{movie.name}: HEVC YUV mismatch"
            if args.player:
                assert run(args.player, "--media-engine", "native", "--probe", movie).strip() == b"6"
        print(f"HEVC {name}: all three planes of six pictures match")

    hevc_wavefront_slices(root, args, "yuv420p", 2)
    hevc_slice_hashes(root, args, "yuv420p")
    unsupported = []
    formats = run(args.ffmpeg, "-hide_banner", "-h", "encoder=libx265")
    if b"yuv420p10le" in formats:
        hevc_main10(root, args)
        hevc_wavefront_slices(root, args, "yuv420p10le", 3)
        hevc_slice_hashes(root, args, "yuv420p10le")
    if b"yuv420p12le" in formats:
        unsupported.append(("main12", "yuv420p12le", "ctu=32"))
    for label, pixel_format, options in unsupported:
        path = root / f"hevc-{label}.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=320x192", "-frames:v", "1",
            "-pix_fmt", pixel_format, "-c:v", "libx265", "-x265-params",
            "log-level=error:pools=2:frame-threads=1:"+options, path)
        result = subprocess.run([args.video, path], capture_output=True, timeout=90)
        assert result.returncode == UNSUPPORTED and not result.stdout, (label, result.returncode)


def main():
    parser = argparse.ArgumentParser()
    for tool in ("ffmpeg", "ffprobe", "packets", "video", "audio"):
        parser.add_argument("--" + tool, required=True, type=Path)
    parser.add_argument("--player", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="bulga-native-") as directory:
        root = Path(directory)
        flat = root / "inter.mp4"
        run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=94x62:rate=24:duration=1",
            "-f", "lavfi", "-i", r"aevalsrc=0.3*sin(2*PI*700*t)*lt(mod(t\,0.12)\,0.06)|0.2*sin(2*PI*2700*t):s=44100:d=1",
            "-c:v", "libx264", "-profile:v", "baseline", "-refs", "1", "-g", "12", "-c:a", "aac", "-b:a", "192k", flat)
        fast = root / "fast.mp4"
        fragmented = root / "fragmented.mp4"
        run(args.ffmpeg, "-v", "error", "-i", flat, "-c", "copy", "-movflags", "+faststart", fast)
        run(args.ffmpeg, "-v", "error", "-i", flat, "-c", "copy", "-movflags", "+empty_moov+default_base_moof+frag_keyframe", fragmented)
        run(args.packets, "--check-seeks", flat)
        expected = run(args.ffmpeg, "-v", "error", "-i", flat, "-map", "0:v:0", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-")
        for path in (flat, fast, fragmented):
            packets(path, args.ffprobe, args.packets)
            assert run(args.video, path) == expected, f"{path.name}: YUV mismatch"
            if args.player:
                assert run(args.player, "--media-engine", "native", "--probe", path).strip() == b"24"
        snr = pcm_snr(flat, args, 2 * 44100)
        print(f"24 cropped AVC pictures exact, stereo AAC-LC {snr:.1f} dB, 44100 samples/channel")
        avc_pictures(root, args)
        avc_large_windows(root, args)
        avc_moving_bands(root, args)
        changing_slices(root, args)
        cabac_pcm_restart(root, args)
        reference_marking(root, args)
        fractional_motion(root, args)
        b_weights(root, args)
        integer_bipred(root, args)
        direct_granularity(root, args)
        hevc_pictures(root, args)
        for rate in (7350, 8000, 11025, 12000, 16000, 22050, 24000, 32000, 44100, 48000, 64000, 88200, 96000):
            mono = root / f"mono-{rate}.m4a"
            run(args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"sine=frequency=681:sample_rate={rate}:duration=0.2",
                "-c:a", "aac", "-aac_pns", "0", "-b:a", "48k", mono)
            pcm_snr(mono, args, rate // 5)
        bframes = root / "reordered.mp4"
        run(args.ffmpeg, "-v", "error", "-i", flat, "-c:v", "libx264", "-bf", "3", "-c:a", "copy", bframes)
        packets(bframes, args.ffprobe, args.packets)
        if args.player:
            for engine in ("auto", "provider", "native"):
                assert run(args.player, "--media-engine", engine, "--probe", bframes).strip() == b"24"
            high10 = root / "high10.mp4"
            run(args.ffmpeg, "-v", "error", "-i", flat, "-an", "-pix_fmt", "yuv420p10le", "-c:v", "libx264", high10)
            unsupported = subprocess.run([args.player, "--media-engine", "native", "--probe", high10], capture_output=True)
            assert unsupported.returncode == 1 and str(-UNSUPPORTED).encode() in unsupported.stdout
        bad = root / "truncated.mp4"
        bad.write_bytes(flat.read_bytes()[:-21])
        assert subprocess.run([args.packets, bad], capture_output=True).returncode == 1


if __name__ == "__main__":
    main()
