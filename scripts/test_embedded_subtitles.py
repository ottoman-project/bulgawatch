#!/usr/bin/env python3
"""Test embedded text selection, normalized cue timing and playback with both providers."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


def run(command, expected=0, **kwargs):
    result = subprocess.run([str(value) for value in command], capture_output=True,
                            text=True, timeout=25, **kwargs)
    assert result.returncode == expected, (command, result.returncode, result.stdout, result.stderr)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--probe", action="append", required=True)
    parser.add_argument("--player", required=True)
    args = parser.parse_args()
    player = Path(args.player).resolve()
    probes = [Path(value).resolve() for value in args.probe]
    fixtures = Path(__file__).resolve().parent.parent / "tests/fixtures"
    srt, ass = fixtures / "subtitles.srt", fixtures / "subtitles.ass"

    def ffmpeg(*arguments):
        return run([args.ffmpeg, "-v", "error", *arguments])

    invalid = [["--sid"], ["--sid", "no", "--sub-delay", "0", "x.mp4"],
               ["--sid", "1", "--sid", "2", "x.mp4"],
               ["--list-tracks", "--probe", "x.mp4"],
               ["--list-tracks", "--scale", "bilinear", "x.mp4"],
               ["--list-tracks", "--dither", "none", "x.mp4"]]
    invalid += [["--sid", value, "x.mp4"] for value in
                ("", "-1", "+1", "1.0", "NaN", "2147483648", "999999999999999999999", " 1", "1 ")]
    invalid += [[mode, "--sid", "1", "x.mp4"] for mode in ("--probe", "--audio-only", "--list-tracks")]
    for sid in ("no", "1"):
        invalid += [["--sid", sid, "--sub-file", str(srt), "x.mp4"],
                    ["--sub-file", str(srt), "--sid", sid, "x.mp4"]]
    for arguments in invalid:
        run([player, *arguments], expected=2)
    for arguments in (["--list-tracks", "missing-input.mkv"], ["--sid", "1", "missing-input.mkv"]):
        run([player, *arguments], expected=1)
    assert "--list-tracks" in run([player, "--help"])
    print("PASS track-selection CLI validation")

    with tempfile.TemporaryDirectory(prefix="bulgawatch-embedded-") as directory:
        root = Path(directory)
        video = root / "video.mp4"
        ffmpeg("-f", "lavfi", "-i", "testsrc2=size=320x180:rate=24:duration=4",
               "-c:v", "libx264", "-pix_fmt", "yuv420p", "-bf", "3", "-g", "24", video)
        multi = root / "two subtitle tracks.mkv"
        ffmpeg("-i", video, "-i", srt, "-i", ass, "-map", "0:v", "-map", "1:s", "-map", "2:s",
               "-c", "copy", "-metadata:s:s:0", "language=eng", "-metadata:s:s:0", "title=English subtitles",
               "-metadata:s:s:1", "language=bul", "-metadata:s:s:1", "title=Български ASS",
               "-disposition:s:0", "default", "-disposition:s:1", "forced", multi)
        listing = run([player, "--list-tracks", multi])
        assert "[0] video codec=h264" in listing, listing
        assert "[1] subtitle codec=subrip language=eng title=English subtitles default=true forced=false" in listing, listing
        assert "[2] subtitle codec=ass language=bul title=Български ASS default=false forced=true" in listing, listing
        assert listing.count("selectable with --sid") == 2, listing
        assert "subtitle" not in run([player, "--list-tracks", video])
        for index in ("0", "3", "2147483647"):
            run([player, "--sid", index, multi], expected=1)
        run([player, "--sid", "1", video], expected=1)
        print("PASS stream metadata, Unicode labels and invalid selections")

        shifted = root / "offset.mkv"
        ffmpeg("-i", multi, "-map", "0", "-c", "copy", "-output_ts_offset", "7.25", shifted)
        mov_text = root / "mov-text.mp4"
        ffmpeg("-i", video, "-i", srt, "-map", "0:v", "-map", "1:s", "-c:v", "copy", "-c:s", "mov_text", mov_text)
        webvtt = root / "webvtt.webm"
        ffmpeg("-i", video, "-i", srt, "-map", "0:v", "-map", "1:s", "-c:v", "libvpx-vp9",
               "-deadline", "realtime", "-cpu-used", "8", "-c:s", "webvtt", webvtt)
        cases = [(multi, 1, srt, 0, 1), (multi, 2, ass, 0, 1),
                 (shifted, 1, srt, 7.25, 1), (shifted, 2, ass, 7.25, 1),
                 (mov_text, 1, srt, 0, 0), (webvtt, 1, srt, 0, 0)]
        for probe in probes:
            for clip, index, reference, origin, exact in cases:
                output = run([probe, clip, index, reference, origin, exact])
                assert "embedded subtitle selection, timeline, reference masks, delay and visibility passed" in output, output
                print(f"PASS {probe.name} {clip.name} stream {index}")

        for selection in ([], ["--sid", "no"]):
            output = run([player, *selection, multi],
                         env=dict(os.environ, BULGAWATCH_TEST_NO_SUBTITLES="1"))
            assert "playback without subtitles passed" in output, output
        av = root / "audio-and-subtitles.mkv"
        ffmpeg("-i", video, "-f", "lavfi", "-i", "sine=frequency=997:sample_rate=48000:duration=4",
               "-i", srt, "-i", ass, "-map", "0:v", "-map", "1:a", "-map", "2:s", "-map", "3:s",
               "-c:v", "copy", "-c:a", "pcm_s16le", "-c:s", "copy", av)
        for mode in ([], ["--video-only"]):
            for index in (2, 3):
                output = run([player, *mode, "--sid", index, av])
                assert "playback subtitle pause, visibility, resize, seek and resume passed" in output, output
                print("PASS playback", mode or "A/V", "stream", index)
            output = run([player, *mode, "--sid", 2, "--sub-delay", "+0.5", av],
                         env=dict(os.environ, BULGAWATCH_TEST_SUB_DELAY_MS="500"))
            assert "playback subtitle delay, paused redraw, reset, seek and resume passed" in output, output
            print("PASS embedded delay", mode or "A/V")


if __name__ == "__main__":
    main()
