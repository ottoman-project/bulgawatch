#!/usr/bin/env python3
"""Exercise the standalone player with fixtures made by the Python standard library."""
from array import array
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import wave
import zlib


def picture(path):
    def chunk(kind, payload):
        return (struct.pack(">I", len(payload)) + kind + payload
                + struct.pack(">I", zlib.crc32(kind + payload)))

    row = b"\0" + bytes(range(192))
    path.write_bytes(b"\x89PNG\r\n\x1a\n"
                     + chunk(b"IHDR", struct.pack(">IIBBBBB", 64, 36, 8, 2, 0, 0, 0))
                     + chunk(b"IDAT", zlib.compress(row * 36)) + chunk(b"IEND", b""))


def sound(path, rate, samples):
    with wave.open(str(path), "wb") as output:
        output.setparams((len(samples), 2, rate, 0, "NONE", ""))
        output.writeframes(struct.pack("<" + "h" * len(samples), *samples) * (rate // 5))


def check(player, folder):
    capture = folder / "output.f32"
    env = dict(os.environ, BULGAWATCH_STATE_DIR=str(folder), BULGAWATCH_TEST_PCM=str(capture),
               BULGAWATCH_TEST_NO_SUBTITLES="1", BULGAWATCH_TEST_FRAME_SIZE="64x36",
               BULGAWATCH_TEST_AUDIO_RATE="48000", BULGAWATCH_TEST_AUDIO_LAYOUT="3")

    def run(*args, status=0):
        result = subprocess.run([player, "--config", "no", *args], env=env, capture_output=True,
                                text=True, timeout=20)
        assert result.returncode == status, (args, result.returncode, result.stdout, result.stderr)
        return result.stdout + result.stderr

    def play(path, *args):
        output = run("--stats", "--audio-only", *args, path)
        assert "section=audio state=ended" in output, output
        return array("f", capture.read_bytes())

    linked = subprocess.check_output(["otool", "-L", player], text=True)
    for library in ("libavformat", "libavcodec", "libavfilter", "libavutil", "libswresample", "libswscale"):
        assert library not in linked, linked

    image = folder / "picture.png"
    picture(image)
    assert run("--probe", image).strip() == "1"
    assert "playback without subtitles passed" in run("--video-only", image)
    assert "no media provider" in run("--probe", "--media-engine", "provider", image, status=2)

    clip = Path(__file__).resolve().parents[1] / "tests/fixtures/main10.266"
    assert "video codec=vvc" in run("--list-tracks", clip)
    assert run("--hwdec", "off", "--probe", clip).strip() == "30"
    env["BULGAWATCH_TEST_FRAME_SIZE"] = "128x72"
    assert "playback without subtitles passed" in run("--hwdec", "off", "--video-only", clip)

    mono = folder / "mono.wav"
    sound(mono, 44100, (8192,))
    assert run("--probe", mono).strip() == "8820"
    assert "audio codec" in run("--list-tracks", mono)
    values = play(mono)
    assert len(values) == 9600 * 2, len(values)
    assert max(abs(x - 0.25) for x in values) < 1e-5
    fast = play(mono, "--speed", "2", "--pitch-correction", "no")
    assert len(fast) == 4800 * 2, len(fast)

    stereo = folder / "stereo.wav"
    sound(stereo, 48000, (16384, -8192))
    delayed = play(stereo, "--audio-delay", "0.05")
    assert len(delayed) == 12000 * 2, len(delayed)
    assert not any(delayed[:2400 * 2])
    assert delayed[2400 * 2:] == array("f", [0.5, -0.25]) * 9600
    advanced = play(stereo, "--audio-delay", "-0.05")
    assert advanced == array("f", [0.5, -0.25]) * 7200, len(advanced)

    surround = folder / "surround.wav"
    sound(surround, 48000, (0, 0, 8192, 0, 0, 0))
    downmix = play(surround, "--audio-channels", "stereo")
    assert len(downmix) == 9600 * 2 and min(downmix) > 0
    assert downmix[::2] == downmix[1::2]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="bulga-native-") as directory:
        check(Path(sys.argv[1]).resolve(), Path(directory))
