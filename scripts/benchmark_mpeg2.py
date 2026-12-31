#!/usr/bin/env python3
"""Measure packet decoding and optional 30-second native player runs on macOS."""
import argparse
import math
import os
import re
import statistics
import struct
import subprocess
import tempfile
from pathlib import Path


WORKLOADS = (("720x480", "30000/1001", 900), ("720x576", "25", 750), ("1920x1080", "30", 900))


def generate(ffmpeg, path, size, rate, frames, noise=False):
    source = f"testsrc2=s={size}:r={rate}"
    if noise:
        source += ",noise=alls=14:allf=t+u:all_seed=262"
    subprocess.run([ffmpeg, "-v", "error", "-f", "lavfi", "-i", source,
                    "-frames:v", str(frames), "-c:v", "mpeg2video", "-bf", "2", "-g", "12",
                    "-q:v", "3", "-aspect", "16:9", "-f", "mpeg2video", path], check=True)


def packets(raw, path):
    data = raw.read_bytes()
    start = 0
    picture = False
    with path.open("wb") as out:
        for match in re.finditer(b"\0\0\1[\0\xb3\xb8]", data):
            if picture:
                out.write(struct.pack(">I", match.start()-start))
                out.write(data[start:match.start()])
                start = match.start()
            picture = match[0][-1] == 0
        out.write(struct.pack(">I", len(data)-start))
        out.write(data[start:])


def measure(cmd, frames):
    with tempfile.TemporaryFile() as output, subprocess.Popen(cmd, stdout=output) as child:
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, cmd)
        output.seek(0)
        times = [int(line) for line in output]
    assert len(times) == frames + 1, (cmd, len(times))
    cpu = usage.ru_utime + usage.ru_stime
    rss = usage.ru_maxrss
    p95 = sorted(times[:-1])[math.ceil(frames*.95)-1]
    return frames*1e9/sum(times), p95/1e6, cpu, rss/2**20


def playback(player, path, size, frames):
    env = dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE=size, BULGAWATCH_TEST_NO_SUBTITLES="1",
               BULGAWATCH_TEST_DIAGNOSTICS="basic")
    proc = subprocess.run([player, "--media-engine", "native", "--video-only", "--stats", "--osd", "no", "--config", "no", "--resume", "no", path],
                          env=env, capture_output=True, text=True, timeout=60, check=True)
    video = [line for line in proc.stderr.splitlines() if "section=video " in line][-1]
    stats = dict(re.findall(r"(\w+)=([^ ]+)", video))
    assert stats["presented"] == stats["decoded"] == str(frames), video
    assert stats["video_ended"] == "true" and stats["late_dropped"] == stats["rebuffer_events"] == "0", video
    assert 29.8 <= float(stats["elapsed_s"]) < 30.7, video
    print(size, video, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", default="ffmpeg")
    parser.add_argument("--native", required=True)
    parser.add_argument("--baseline", help="Previous native decoder probe to benchmark on the same packets")
    parser.add_argument("--reference")
    parser.add_argument("--include-noise", action="store_true", help="Also decode 720p with seeded temporal noise")
    parser.add_argument("--player")
    parser.add_argument("--runs", type=int, default=11)
    parser.add_argument("--threads", type=int, choices=(1, 4), default=4)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("--runs must be positive")
    with tempfile.TemporaryDirectory() as tmp:
        workloads = [(*workload, False) for workload in WORKLOADS]
        if args.include_noise:
            workloads.append(("1280x720", "30", 900, True))
        for size, rate, count, noise in workloads:
            label = size + (" noisy" if noise else "")
            raw, data = Path(tmp)/(size+".m2v"), Path(tmp)/(size+".packets")
            generate(args.ffmpeg, raw, size, rate, 120, noise)
            packets(raw, data)
            mode = "--benchmark" if args.threads == 4 else "--benchmark-serial"
            commands = {"Yugo": [args.native, mode, data]}
            if args.baseline:
                commands["Baseline"] = [args.baseline, mode, data]
            if args.reference:
                commands["FFmpeg"] = [args.reference, str(args.threads), data]
            results = {name: [] for name in commands}
            order = list(commands)
            for run in range(args.runs+1):
                order = order[1:] + order[:1]
                for name in order:
                    sample = measure(commands[name], 120)
                    if run:
                        results[name].append(sample)
            rates = {}
            for name, samples in results.items():
                fps, p95, cpu, rss = map(statistics.median, zip(*samples))
                rates[name] = fps
                print(f"{label} {name} {fps:.1f} fps  p95 {p95:.3f} ms  CPU {cpu:.3f} s  RSS {rss:.1f} MiB", flush=True)
            for name in ("Baseline", "FFmpeg"):
                if name in rates:
                    print(f"Native / {name} throughput {rates['Yugo']/rates[name]:.2f}x", flush=True)
            assert rates["Yugo"] >= count/30
            if args.player:
                movie = Path(tmp)/(size+"-30.m2v")
                generate(args.ffmpeg, movie, size, rate, count, noise)
                playback(args.player, movie, size, count)


if __name__ == "__main__":
    main()
