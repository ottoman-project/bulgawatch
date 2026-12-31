"""Capture large live allocations in the macOS rolling-queue benchmark."""
import argparse
from bisect import bisect_right
from collections import Counter
from functools import cache
import json
import os
from pathlib import Path
import re
from statistics import median
import subprocess
import sys

from run import QUEUE_MODES, run_reader


def decoder_sites(binary):
    symbols = subprocess.check_output(["nm", "-n", binary], text=True)
    entries = sorted((int(addr, 16), name) for addr, name in
                     re.findall(r"^([0-9a-fA-F]+) [Tt] (.+)$", symbols, re.MULTILINE))
    if not entries:
        raise ValueError("the reader needs its local symbols for allocation attribution")
    addresses, names = zip(*entries)

    @cache
    def find(stack):
        sites = []
        for pc in stack:
            index = bisect_right(addresses, int(pc, 16)) - 1
            if index >= 0:
                name = names[index].removeprefix("_yugo_")
                if name.startswith(("avc_", "mp4_", "codec_")):
                    sites.append(re.sub(r"_[0-9a-f]{20}$", "", name))
        return " / ".join(sites[:2]) or "other"

    return find


def analyze(path, site):
    live = {}
    requests = Counter()
    total = peak = 0
    peak_counts = None
    sampled_rss = resident = 0
    with path.open() as log:
        for line in log:
            kind, pointer, *fields = line.split()
            if kind == "R":
                sampled_rss, resident = int(pointer), int(fields[0])
            elif kind == "+":
                size = int(fields[0])
                if pointer in live:
                    raise ValueError(f"duplicate live allocation {pointer}")
                requests[size] += 1
                live[pointer] = size, site(tuple(fields[1:]))
                total += size
                if total > peak:
                    peak_counts = Counter(live.values())
                    peak = total
            elif kind == "-":
                size, _ = live.pop(pointer)
                total -= size
            else:
                raise ValueError(f"unknown allocation record {kind}")
    if not peak_counts or not sampled_rss:
        raise ValueError(f"empty allocation capture in {path}")
    allocations = [
        dict(bytes_each=size, site=origin, count=n)
        for (size, origin), n in sorted(peak_counts.items(), key=lambda pair: -pair[0][0] * pair[1])
    ]
    return dict(live_peak=peak, allocations=allocations, requests_by_size=requests, sampled_rss=sampled_rss,
                resident_in_live_buffers=resident, remaining_bytes=total)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reader", type=Path, help="control executable from run.py --compare-compact or --compare-reuse")
    parser.add_argument("clip", type=Path)
    parser.add_argument("output", type=Path, help="fresh directory for allocation logs and summary.json")
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--compare-reuse", action="store_true", help="compare the original rolling queue to reference reuse")
    args = parser.parse_args()
    if sys.platform != "darwin" or args.rounds < 1:
        parser.error("the reader requires macOS and at least one round")
    binary = args.reader.resolve(strict=True)
    clip = args.clip.resolve(strict=True)
    output = args.output.resolve()
    output.mkdir(parents=True)
    library = output / "retained.dylib"
    subprocess.run(["cc", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-dynamiclib",
                    Path(__file__).with_suffix(".c"), "-o", library], check=True)
    sites = decoder_sites(binary)
    expected = None
    reports = []
    modes = ("compact", "reuse") if args.compare_reuse else ("batch", "compact")
    for i in range(args.rounds):
        for mode in (modes if i % 2 == 0 else reversed(modes)):
            path = output / f"{i+1}-{mode}.log"
            env = dict(os.environ, DYLD_INSERT_LIBRARIES=str(library), BW_ALLOC_LOG=str(path),
                       BW_COMPACT=QUEUE_MODES[mode])
            stdout, _, rss_mib = run_reader([binary, clip], output, env)
            frames, checksum, _ = map(int, stdout.split())
            if frames <= 0 or (expected and (frames, checksum) != expected):
                raise ValueError("reader output differs between captures")
            expected = frames, checksum
            reports.append(dict(round=i+1, mode=mode, process_rss_mib=rss_mib, **analyze(path, sites)))
    (output / "summary.json").write_text(json.dumps(dict(clip=str(clip), frames=frames,
                                                        checksum=checksum, runs=reports), indent=2))
    for mode in modes:
        runs = [r for r in reports if r["mode"] == mode]
        live = median(r["live_peak"] for r in runs) / 2**20
        rss = median(r["sampled_rss"] for r in runs) / 2**20
        covered = median(r["resident_in_live_buffers"] for r in runs) / 2**20
        print(f"{mode}: live peak {live:.2f} MiB; sampled RSS peak {rss:.2f} MiB, "
              f"including {covered:.2f} MiB resident in traced buffers")


if __name__ == "__main__":
    main()
