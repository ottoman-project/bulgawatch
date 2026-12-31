#!/usr/bin/env python3
"""Check pitch/duration from PCM, media clocks, and real player speed controls."""
import argparse
import array
import math
import os
from pathlib import Path
import subprocess
import tempfile

from test_diagnostics import reports


def run(command, expected=0, **kwargs):
    result = subprocess.run([str(x) for x in command], capture_output=True, timeout=25, **kwargs)
    assert result.returncode == expected, (command, result.returncode, result.stdout[:2000], result.stderr)
    return result


def pcm_check(data, speed, pitch, duration, label):
    values = array.array("f", data)
    assert values and len(values) % 2 == 0 and all(math.isfinite(x) for x in values), label
    actual_duration = len(values) / 2 / 48000
    assert abs(actual_duration - duration / speed) < 0.045, (label, actual_duration, duration / speed)
    margin = min(0.15, actual_duration / 5)
    middle = values[int(margin * 48000) * 2:int((actual_duration - margin) * 48000) * 2:2]
    assert max(middle) > 0.05, (label, "silent")
    crossings = sum(a <= 0 < b for a, b in zip(middle, middle[1:]))
    frequency = crossings * 48000 / len(middle)
    expected = 443 * (1 if pitch == "yes" else speed)
    assert abs(frequency - expected) < max(4, 2 * 48000 / len(middle)), (label, frequency, expected)
    print(f"PASS {label}: {actual_duration:.4f}s, {frequency:.2f}Hz")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--decode", action="append", required=True)
    parser.add_argument("--session", action="append", required=True)
    parser.add_argument("--player", required=True)
    args = parser.parse_args()
    player = Path(args.player).resolve()
    decoders = [Path(x).resolve() for x in args.decode]
    env = {k: v for k, v in os.environ.items() if not k.startswith("BULGAWATCH_TEST_")}
    for value in ("", "nan", "inf", "-inf", "0", "0.099", "10.01", "1e99", "1x", " 1", "1 "):
        run([player, "--speed", value, "unused"], expected=2)
    for options in (["--speed"], ["--pitch-correction"], ["--pitch-correction", "maybe", "unused"],
                    ["--speed", "1", "--speed", "2", "unused"],
                    ["--pitch-correction", "yes", "--pitch-correction", "no", "unused"],
                    ["--speed", "1", "--probe", "unused"],
                    ["--pitch-correction", "no", "--list-tracks", "unused"]):
        run([player, *options], expected=2)
    with tempfile.TemporaryDirectory(prefix="bulgawatch-speed-") as directory:
        root = Path(directory)
        fixture = root / "build/fixtures/edirne-audio.wav"
        fixture.parent.mkdir(parents=True)
        def tone(extra=(), output=fixture, duration=3):
            run([args.ffmpeg, "-v", "error", "-y", "-f", "lavfi", "-i",
                 f"sine=frequency=443:sample_rate=44100:duration={duration}", "-c:a", "pcm_s16le", *extra, output])
        tone()
        for binary in decoders:
            for speed in (0.1, 0.25, 0.5, 1, 1.25, 2, 4, 10):
                for pitch in ("yes", "no"):
                    for start in (0, 0.5):
                        result = run([binary, speed, pitch, start], cwd=root)
                        pcm_check(result.stdout, speed, pitch, 3 - start, f"{binary.name} {speed}x pitch={pitch} seek={start}")
        for binary in args.session:
            print(run([Path(binary).resolve()], cwd=root).stdout.decode().strip())
        tone(["-output_ts_offset", "7.25", "-f", "matroska"])
        for binary in decoders:
            for pitch in ("yes", "no"):
                result = run([binary, 2, pitch, 0.5], cwd=root)
                pcm_check(result.stdout, 2, pitch, 2.5, f"{binary.name} offset 7.25s")
        tone(["-af", "aselect='not(between(t,1,2))'", "-f", "matroska"])
        for binary in decoders:
            for speed in (0.5, 2):
                for pitch in ("yes", "no"):
                    data = array.array("f", run([binary, speed, pitch, 0], cwd=root).stdout)
                    assert abs(len(data) / 96000 - 3 / speed) < 0.05
                    silent = data[int(1.3 / speed * 48000) * 2:int(1.7 / speed * 48000) * 2]
                    assert silent and max(abs(x) for x in silent) < 0.00001, (binary, speed, pitch)
        print("PASS timestamp gaps remain silent at both speeds and pitch modes")

        av, video, tail = root / "av.mkv", root / "video.mkv", root / "tail.mkv"
        subtitle = root / "speed.srt"
        subtitle.write_text("1\n00:00:01,000 --> 00:00:02,000\nMedia time\n")
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=320x180:rate=24:duration=3",
             "-f", "lavfi", "-i", "sine=frequency=443:sample_rate=48000:duration=3", "-c:v", "libx264",
             "-pix_fmt", "yuv420p", "-g", "24", "-bf", "3", "-c:a", "pcm_s16le", av])
        run([args.ffmpeg, "-v", "error", "-i", av, "-an", "-c:v", "copy", video])
        run([args.ffmpeg, "-v", "error", "-i", av, "-c:v", "copy", "-af", "atrim=duration=1", "-c:a", "pcm_s16le", tail])
        for speed in (0.5, 2):
            for mode in ([], ["--video-only"]):
                for pitch in ("yes", "no"):
                    result = run([player, "--stats", "--speed", speed, "--pitch-correction", pitch, "--sub-file", subtitle, *mode, av],
                                 text=True, env=dict(env, BULGAWATCH_TEST_DIAGNOSTICS="steady", BULGAWATCH_TEST_SPEED_SUBTITLES="1"))
                    summary, _ = reports(result)
                    assert int(summary["presented"]) == 72 and int(summary["late_dropped"]) == 0, summary
                    assert abs(float(summary["elapsed_s"]) - 3 / speed) < 0.65, summary
                    assert int(summary["underrun_frames"]) == 0, summary
                    if not mode:
                        assert abs(float(summary["position_s"]) - 3) < 0.05, summary
                        assert float(summary["av_abs_max_ms"]) < 50, summary
                    print("PASS player", speed, pitch, mode or "A/V", summary["elapsed_s"])
            for path in (video, tail):
                result = run([player, "--stats", "--speed", speed, path], text=True,
                             env=dict(env, BULGAWATCH_TEST_DIAGNOSTICS="steady"))
                summary, _ = reports(result)
                assert int(summary["presented"]) == 72 and int(summary["late_dropped"]) == 0, summary
                assert abs(float(summary["elapsed_s"]) - 3 / speed) < 0.65, summary
        for speed, bound in ((.1, "low"), (10, "high")):
            for mode in ([], ["--video-only"]):
                result = run([player, "--stats", "--speed", speed, *mode, av], text=True,
                             env=dict(env, BULGAWATCH_TEST_SPEED_BOUNDS=bound))
                summary, _ = reports(result)
                assert summary["paused"] == "true" and int(summary["rate_changes"]) == 3, summary
                assert int(summary["seeks"]) == 0 and int(summary["video_generation"]) == 0, summary
                assert "wide speed bounds" in result.stdout
        short = root / "short.mkv"
        run([args.ffmpeg, "-v", "error", "-i", av, "-t", "0.8", "-c:v", "libx264", "-c:a", "pcm_s16le", short])
        for speed in (.1,10):
            for pitch in ("yes","no"):
                result = run([player, "--stats", "--audio-only", "--speed", speed, "--pitch-correction", pitch, short], text=True, env=env)
                summary, _ = reports(result)
                assert summary["state"] == "ended" and abs(float(summary["position_s"]) - .8) < .002, summary
                assert abs(float(summary["elapsed_s"]) - .8 / speed) < .5, summary
                assert int(summary["underrun_frames"]) == 0, summary
        print("PASS 0.1x/10x bounds, paused controls and audio EOF in both pitch modes")
        for mode in ([], ["--video-only"]):
            result = run([player, "--stats", "--speed", "1.2", *mode, av], text=True,
                         env=dict(env, BULGAWATCH_TEST_SPEED_CONTROLS="1"))
            summary, _ = reports(result)
            assert int(summary["rate_changes"]) == 6 and int(summary["seeks"]) == 2, summary
            assert int(summary["video_generation"]) == 2, summary
            assert "speed controls, pitch toggle, paused preview, seek and reset passed" in result.stdout
            print("PASS controls", mode or "A/V")
        for path, mode in ((av, []), (av, ["--video-only"]), (video, []), (tail, [])):
            result = run([player, "--stats", *mode, path], text=True,
                         env=dict(env, BULGAWATCH_TEST_RETIME="1"))
            summary, _ = reports(result)
            assert int(summary["rate_changes"]) == 13 and int(summary["seeks"]) == 0, summary
            assert int(summary["video_generation"]) == 0, summary
            assert int(summary["decoded"]) == int(summary["presented"]) == 72, summary
            for field in ("worker_invalidated", "seek_discarded", "late_dropped", "underrun_frames"):
                assert int(summary[field]) == 0, (field, summary)
            assert summary["video_ended"] == "true", summary
            assert 3.1 < float(summary["elapsed_s"]) < 6, summary
            assert float(summary["av_abs_max_ms"]) < 75, summary
            assert "retime kept pending frame, paused picture, queued video and EOF" in result.stdout
            print("PASS retained video", path.name, mode or "A/V", summary["elapsed_s"])
        for pitch in ("yes", "no"):
            result = run([player, "--stats", "--audio-only", "--speed", "2", "--pitch-correction", pitch, av], text=True, env=env)
            summary, _ = reports(result)
            assert summary["state"] == "ended" and abs(float(summary["elapsed_s"]) - 1.5) < 0.5, summary
            assert abs(float(summary["position_s"]) - 3) < 0.05, summary
        print("PASS audio-only speed and pitch options")


if __name__ == "__main__":
    main()
