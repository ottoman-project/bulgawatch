#!/usr/bin/env python3
"""Compare the Yugo decoder with FFmpeg CLI output on a generated B-frame clip."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def run(args, **kwargs):
    return subprocess.run(args, check=True, capture_output=True, timeout=30, **kwargs).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--binary", action="append", required=True)
    parser.add_argument("--seek-binary", action="append", default=[])
    args = parser.parse_args()
    binaries = [str(Path(path).resolve()) for path in args.binary]
    with tempfile.TemporaryDirectory(prefix="bulgawatch-decode-") as directory:
        root = Path(directory)
        fixture = root / "build/fixtures/edirne.mp4"
        fixture.parent.mkdir(parents=True)
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=48x32:rate=24",
             "-frames:v", "24", "-c:v", "libx264", "-pix_fmt", "yuv420p", "-bf", "3", str(fixture)])
        pixels = run([args.ffmpeg, "-v", "error", "-i", str(fixture),
                      "-vf", "extractplanes=y", "-f", "rawvideo", "-"])
        assert len(pixels) == 48 * 32 * 24, "oracle frame count differs"
        checksum = 0
        for byte in pixels:
            checksum = (checksum * 31 + byte) % 1000000007
        expected = f"24\n{checksum}\n".encode()
        for binary in binaries:
            actual = run([binary], cwd=root)
            assert actual == expected, (binary, actual, expected)
            print(f"PASS {Path(binary).name}: 24 frames, luma checksum {checksum}")
        for binary in args.seek_binary:
            output = run([str(Path(binary).resolve())], cwd=root)
            assert output == b"seek-after-EOF passed\n", (binary, output)
            print(f"PASS {Path(binary).name}: seek after EOF and decode forward")
        fixture.unlink()
        for binary in binaries:
            result = subprocess.run([binary], cwd=root, capture_output=True, timeout=30)
            assert result.returncode == 1, ("missing-input failure", binary, result.returncode)
        print("PASS missing-input error path")


if __name__ == "__main__":
    main()
