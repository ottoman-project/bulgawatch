#!/usr/bin/env python3
"""Validate Yugo audio decode, mono-to-stereo conversion and 44.1->48 kHz drain against CLI PCM."""
import argparse
import array
import math
from pathlib import Path
import subprocess
import tempfile


def run(args, **kwargs):
    result = subprocess.run(args, capture_output=True, timeout=30, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}: " + result.stderr.decode(errors="replace") +
                           (result.stdout.decode(errors="replace") if len(result.stdout) < 1024 else ""))
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--binary", action="append", required=True)
    parser.add_argument("--session", action="append", default=[])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="bulgawatch-audio-") as directory:
        root = Path(directory)
        fixture = root / "build/fixtures/edirne-audio.wav"
        fixture.parent.mkdir(parents=True)
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "sine=frequency=997:sample_rate=44100:duration=1",
             "-c:a", "pcm_s16le", str(fixture)])
        reference = run([args.ffmpeg, "-v", "error", "-i", str(fixture), "-af",
                         "aformat=sample_fmts=flt:sample_rates=48000:channel_layouts=stereo", "-f", "f32le", "-"])
        assert len(reference) == 48000 * 8, ("reference count", len(reference))
        expected = array.array("f", reference)
        for binary in args.binary:
            actual_bytes = run([str(Path(binary).resolve())], cwd=root)
            assert len(actual_bytes) == len(reference), (binary, len(actual_bytes), len(reference))
            actual = array.array("f", actual_bytes)
            assert all(math.isfinite(x) for x in actual), "non-finite PCM"
            peak = max(abs(a - b) for a, b in zip(actual, expected))
            assert peak < 0.0001, (binary, "peak sample error", peak)
            assert max(abs(x) for x in actual) > 0.05, "silent output"
            print(f"PASS {Path(binary).name}: 48000 stereo frames; peak sample error {peak:.8g}")

        for binary in args.session:
            print(run([str(Path(binary).resolve())], cwd=root).decode().strip())

        run([args.ffmpeg, "-v", "error", "-y", "-f", "lavfi", "-i",
             "sine=frequency=997:sample_rate=44100:duration=1", "-c:a", "aac", "-f", "mp4", str(fixture)])
        reference = run([args.ffmpeg, "-v", "error", "-i", str(fixture), "-af",
                         "aformat=sample_fmts=flt:sample_rates=48000:channel_layouts=stereo", "-f", "f32le", "-"])
        expected = array.array("f", reference)
        assert 48000 * 8 <= len(reference) <= 50000 * 8, len(reference)
        for binary in args.binary:
            actual_bytes = run([str(Path(binary).resolve())], cwd=root)
            assert len(actual_bytes) == len(reference), (binary, "AAC length", len(actual_bytes), len(reference))
            actual = array.array("f", actual_bytes)
            assert all(math.isfinite(x) for x in actual), "non-finite AAC PCM"
            peak = max(abs(a - b) for a, b in zip(actual, expected))
            assert peak < 0.0001, (binary, "AAC sample error", peak)
            print(f"PASS {Path(binary).name}: AAC {len(actual) // 2} stereo frames; peak sample error {peak:.8g}")


if __name__ == "__main__":
    main()
