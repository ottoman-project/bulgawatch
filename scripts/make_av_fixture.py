#!/usr/bin/env python3
"""Create a 12-second local A/V smoke fixture, with a white flash and tone each second."""
import argparse
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--ffmpeg", default="ffmpeg")
parser.add_argument("--output", type=Path, default=Path("build/fixtures/edirne-av.mp4"))
parser.add_argument("--pixel-format", choices=("yuv420p", "yuv420p10le"), default="yuv420p")
args = parser.parse_args()
args.output.parent.mkdir(parents=True, exist_ok=True)
subprocess.run([args.ffmpeg, "-v", "error", "-n", "-f", "lavfi", "-i",
    "testsrc2=size=640x360:rate=30:duration=12", "-f", "lavfi", "-i",
    "aevalsrc=0.12*sin(2*PI*880*t)*lt(mod(t\\,1)\\,0.1):s=48000:d=12",
    "-vf", "drawbox=x=20:y=20:w=120:h=80:color=white:t=fill:enable='lt(mod(t,1),0.1)'",
    "-c:v", "libx264", "-pix_fmt", args.pixel_format, "-g", "30", "-bf", "2",
    "-color_primaries", "bt709", "-color_trc", "bt709", "-colorspace", "bt709", "-color_range", "tv",
    "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart", "-shortest", str(args.output)],
    check=True, timeout=60)
print(args.output)
