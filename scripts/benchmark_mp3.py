#!/usr/bin/env python3
"""Compare optimized native Layer III decoding with libmpg123 on identical frames."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import statistics
import tempfile

from test_mp3 import encode, run


def measure(command, path, rate):
    rows = [tuple(map(int, line.split())) for line in run([*command, path]).splitlines()]
    if not rows:
        raise ValueError(f"no decoded frames in {path}")
    fractions = sorted(ns * rate / (samples * 1e9) for samples, ns in rows)
    return [n for n, _ in rows], sum(t for _, t in rows), fractions[math.ceil(.99*len(rows))-1]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("native","reference","ffmpeg"):
        p.add_argument("--"+name,required=True)
    p.add_argument("--runs",type=int,default=11)
    p.add_argument("--report-only",action="store_true")
    args = p.parse_args()
    if args.runs < 1:
        p.error("runs must be positive")
    sums = [0,0]
    passed = True
    with tempfile.TemporaryDirectory() as tmp:
        for name,rate,ch,vbr in (("stereo-cbr",44100,2,False),("transients-vbr",48000,2,True),
                                 ("lsf-mono",22050,1,True),("mpeg25-mono",8000,1,False),
                                 ("broadband-stereo",44100,2,False)):
            path = Path(tmp)/(name+".mp3")
            if name == "broadband-stereo":
                run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "anoisesrc=seed=1:color=pink:r=44100:d=8",
                     "-f","lavfi","-i","anoisesrc=seed=2:color=pink:r=44100:d=8","-filter_complex","amerge=inputs=2",
                     "-c:a","libmp3lame","-b:a","256k","-write_xing","0","-id3v2_version","0",path])
            else:
                encode(args.ffmpeg,path,rate,ch,duration=8,vbr=vbr)
            times = [[],[]]
            fractions = []
            sequence = None
            for i in range(args.runs+1):
                for j in ((1,0) if i%2 else (0,1)):
                    cmd = [args.reference] if j else [args.native,"--benchmark"]
                    frames,elapsed,p99 = measure(cmd,path,rate)
                    if sequence is not None and frames != sequence:
                        raise ValueError(f"frame counts differ for {name}")
                    sequence = frames
                    if i:
                        times[j].append(elapsed)
                        if j == 0:
                            fractions.append(p99)
            native,reference = map(statistics.median,times)
            ratio = native/reference
            p99 = statistics.median(fractions)
            sums[0] += native
            sums[1] += reference
            passed &= ratio <= 1.25 and p99 < .10
            print(json.dumps(dict(workload=name,sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                                  frames=len(sequence),native_ms=native/1e6,reference_ms=reference/1e6,
                                  ratio=ratio,p99_fraction=p99)),flush=True)
    ratio = sums[0]/sums[1]
    print(json.dumps(dict(aggregate=ratio,passed=passed and ratio <= 1)))
    return int(not args.report_only and not (passed and ratio <= 1))


if __name__ == "__main__":
    raise SystemExit(main())
