#!/usr/bin/env python3
"""Exercise real Yugo playback policy using simulated window/audio devices."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--ffmpeg", required=True)
parser.add_argument("--binary", required=True)
args = parser.parse_args()
binary = str(Path(args.binary).resolve())
subtitle = str(Path(__file__).resolve().parent.parent / "tests/fixtures/subtitles.srt")

def run(arguments, expected=0, **kwargs):
    result = subprocess.run([binary] + arguments, capture_output=True, text=True, timeout=20, **kwargs)
    assert result.returncode == expected, (arguments, result.returncode, result.stdout, result.stderr)
    return result.stdout

for arguments in (["--unknown"], ["--sub-file"], ["--audio-only", "--sub-file", "x.srt", "x.mp4"],
                  ["--probe", "--video-only", "x.mp4"], ["--probe", "x.mp4", "y.mp4"],
                  ["--scale"], ["--scale", "nearest", "x.mp4"],
                  ["--scale", "bilinear", "--scale", "lanczos3", "x.mp4"],
                  ["--scale", "lanczos3", "--audio-only", "x.mp4"],
                  ["--scale", "bilinear", "--probe", "x.mp4"]):
    run(arguments, expected=2)
for arguments in (["--dither"], ["--dither", "random", "x.mp4"],
                  ["--dither", "none", "--dither", "ordered", "x.mp4"],
                  ["--dither", "ordered", "--audio-only", "x.mp4"],
                  ["--dither", "none", "--probe", "x.mp4"]):
    run(arguments, expected=2)
for value in ("", "no", "NaN", "inf", "-inf", "1e9999", "3600.001", "-3600.001", "1s", "1.2.3", " 1", "1 ", "--video-only"):
    run(["--sub-delay", value, "--sub-file", "x.srt", "x.mp4"], expected=2)
for arguments in (["--sub-delay"], ["--sub-delay", "0", "x.mp4"],
                  ["--sub-delay", "0", "--sub-delay", "1", "--sub-file", "x.srt", "x.mp4"],
                  ["--audio-only", "--sub-file", "x.srt", "--sub-delay", "1", "x.mp4"],
                  ["--probe", "--sub-file", "x.srt", "--sub-delay", "1", "x.mp4"]):
    run(arguments, expected=2)
help_text = run(["--help"])
assert "Usage: bulgawatch" in help_text
assert run([]) == help_text
assert "--help" in run(["--probe"], expected=2)
for option in ("--media-engine auto|native|provider", "--hwdec auto|on|off", "--sub-delay",
               "--sub-file", "--scale", "--dither", "--config", "--stats"):
    assert option in help_text, option
for line in help_text.splitlines():
    assert len(line) <= 80, line

with tempfile.TemporaryDirectory(prefix="bulgawatch-playback-") as directory:
    fixture = Path(directory) / "-clip with spaces.mp4"
    subprocess.run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=320x180:rate=24:duration=4",
        "-f", "lavfi", "-i", "sine=frequency=997:sample_rate=44100:duration=4", "-c:v", "libx264",
        "-pix_fmt", "yuv420p", "-bf", "3", "-g", "24", "-c:a", "aac", "-shortest", str(fixture)],
        check=True, timeout=30, capture_output=True)
    assert run(["--probe", "--", fixture.name], cwd=directory) == "96\n"
    for mode in ([], ["--video-only"]):
        for scale in ([], ["--scale", "bilinear"], ["--scale", "lanczos3"]):
            dither = [] if not scale else ["--dither", "none" if scale[-1] == "bilinear" else "ordered"]
            output = run(mode + scale + dither + ["--sub-file", subtitle, "--", fixture.name], cwd=directory)
            assert f"dither {dither[-1] if dither else 'ordered'}" in output, output
            expected_scale = scale[-1] if scale else "bilinear"
            assert f"scaler {expected_scale}" in output, output
            assert "playback subtitle pause, visibility, resize, seek and resume passed" in output, output
            print("PASS", "A/V" if not mode else "video-only", output.strip())

    for mode in ([], ["--video-only"]):
        for delay in ("+0.5", "-0.5"):
            output = run(mode + ["--sub-file", subtitle, "--sub-delay", delay, str(fixture)],
                         env=dict(os.environ, BULGAWATCH_TEST_SUB_DELAY_MS=str(int(float(delay) * 1000))))
            assert "playback subtitle delay, paused redraw, reset, seek and resume passed" in output, output
            print("PASS delay", delay, "A/V" if not mode else "video-only", output.strip())

    high_depth = Path(directory) / "ten-bit.mp4"
    subprocess.run([args.ffmpeg, "-v", "error", "-i", str(fixture), "-c:v", "libx264",
        "-pix_fmt", "yuv420p10le", "-g", "24", "-bf", "3", "-c:a", "copy", str(high_depth)],
        check=True, timeout=30, capture_output=True)
    for mode in ([], ["--video-only"]):
        output = run(mode + ["--scale", "lanczos3", "--sub-file", subtitle, str(high_depth)])
        assert "video sample mask 1023" in output, output
        assert "playback subtitle pause, visibility, resize, seek and resume passed" in output, output
        print("PASS 10-bit", "A/V" if not mode else "video-only", output.strip())

    encoders = subprocess.check_output([args.ffmpeg, "-hide_banner", "-encoders"])
    if b"libx265" in encoders:
        hevc = Path(directory) / "dependent-hd.mp4"
        subprocess.run([args.ffmpeg, "-v", "error", "-i", str(fixture), "-vf", "scale=1280:720",
                        "-c:v", "libx265", "-preset", "ultrafast", "-tag:v", "hvc1",
                        "-x265-params", "log-level=error:pools=2:frame-threads=1:keyint=120:scenecut=0:"
                        "bframes=4:b-adapt=0:b-pyramid=1:open-gop=0", "-c:a", "copy", str(hevc)],
                       check=True, timeout=30, capture_output=True)
        output = run(["--media-engine", "native", "--sub-file", subtitle, str(hevc)],
                     env=dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE="1280x720"))
        assert "playback subtitle pause, visibility, resize, seek and resume passed" in output, output
        print("PASS native HD HEVC playback controls", output.strip())

    if b"libsvtav1" in encoders:
        for name, audio in (("av1.mp4", "copy"), ("av1.webm", "libopus")):
            movie = Path(directory) / name
            subprocess.run([args.ffmpeg, "-v", "error", "-i", str(fixture), "-vf", "scale=1280:720",
                            "-pix_fmt", "yuv420p10le", "-c:v", "libsvtav1", "-preset", "10", "-crf", "40", "-g", "48",
                            "-c:a", audio, str(movie)], check=True, timeout=30, capture_output=True)
            output = run(["--media-engine", "native", "--sub-file", subtitle, str(movie)],
                         env=dict(os.environ, BULGAWATCH_TEST_FRAME_SIZE="1280x720"))
            assert "video sample mask 1023" in output, output
            assert "playback subtitle pause, visibility, resize, seek and resume passed" in output, output
            print("PASS native", name, "playback controls", output.strip())
    else:
        print("libsvtav1 not found: skipped AV1 playback controls")
