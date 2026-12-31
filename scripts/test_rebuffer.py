#!/usr/bin/env python3
"""Inject video-only decoder delays into the real player with simulated devices."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from test_diagnostics import fields, reports, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--binary", required=True)
    parser.add_argument("--case", action="append", help="Run only the named scenarios")
    args = parser.parse_args()
    base_env = {k: v for k, v in os.environ.items() if not k.startswith("BULGAWATCH_TEST_")}
    with tempfile.TemporaryDirectory(prefix="bulgawatch-rebuffer-") as directory:
        root = Path(directory)
        clip, tail = root / "clip.mkv", root / "tail.mkv"
        for path, video_duration, audio_duration in ((clip, 24, 24), (tail, 1.8, 4)):
            run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i",
                 f"testsrc2=size=320x180:rate=24:duration={video_duration}",
                 "-f", "lavfi", "-i", f"sine=frequency=997:sample_rate=48000:duration={audio_duration}",
                 "-c:v", "libx264", "-pix_fmt", "yuv420p", "-bf", "3", "-g", "48", "-c:a", "pcm_s16le", path])
        cases = args.case or ["burst", "stall", "steady", "start", "late", "latency", "pause", "speed", "seek", "quit", "eof", "render", "drawable", "video-only", "quiet"]
        for case in cases:
            slowdown = case if case in ("stall", "steady", "start", "late") else "none" if case in ("render", "drawable") else "burst"
            options = ["--osd", "no"] if case == "quiet" else ["--stats"]
            if case == "video-only":
                options.append("--video-only")
            mode = "video-only" if case == "late" else case
            environment = dict(base_env, BULGAWATCH_TEST_REBUFFER=mode, BULGAWATCH_TEST_DECODE_SLOW=slowdown)
            if case == "latency":
                environment["BULGAWATCH_TEST_AUDIO_LATENCY"] = "1"
            try:
                result = run([args.binary, "--media-engine", "provider", *options, tail if case == "eof" else clip], timeout=35,
                             env=environment)
            except subprocess.TimeoutExpired as error:
                print((error.stdout or b"").decode(errors="replace"))
                print((error.stderr or b"").decode(errors="replace"))
                raise
            window = [fields(line) for line in result.stdout.splitlines() if line.startswith("rebuffer-window ")]
            assert len(window) == 1 and window[0]["mode"] == mode, result.stdout
            delayed = [fields(line) for line in result.stderr.splitlines() if line.startswith("[decode-slow]")]
            assert len(delayed) == 1 and (int(delayed[0]["delayed"]) > 0) == (slowdown != "none"), result.stderr
            if case == "quiet":
                assert "[stats]" not in result.stderr and int(window[0]["cycles"]) >= 1, (result.stderr, window)
                assert int(window[0]["presents"]) >= 20, window
                print("quiet: recovery works with statistics and OSD disabled", flush=True)
                continue
            summary, _ = reports(result)
            assert int(window[0]["presents"]) == int(summary["presented"]), (window, summary)
            events = int(summary["rebuffer_events"])
            completed = int(summary["rebuffer_completed"])
            cancelled = int(summary["rebuffer_cancelled"])
            assert events == completed + cancelled + (summary["rebuffer_active"] == "true"), summary
            assert summary["video_generation"] == ("1" if case == "seek" else "0"), summary
            assert summary["seeks"] == ("1" if case == "seek" else "0"), summary
            assert summary["generation"] == ("2" if case == "speed" else "1" if case == "seek" else "0"), summary
            assert summary["rate_changes"] == ("2" if case == "speed" else "0"), summary
            if case == "late":
                assert events == 0 and float(summary["av_abs_max_ms"]) < 700, summary
            elif case in ("render", "drawable", "video-only"):
                assert events == 0 and summary["rebuffer_discarded"] == "0", summary
            elif case == "quit":
                assert events == 1 and summary["rebuffer_active"] == "true", summary
            elif case == "seek":
                assert cancelled == 1 and summary["rebuffer_active"] == "false", summary
            else:
                assert completed >= (2 if case in ("steady", "start") else 1) and cancelled == 0, summary
                assert summary["rebuffer_active"] == "false" and summary["video_held"] == "false", summary
                assert float(summary["rebuffer_avg_ms"]) >= 150, summary
                assert int(summary["rebuffer_discarded"]) > 0, summary
                if case == "eof":
                    assert summary["video_ended"] == "true", summary
                    assert float(summary["position_s"]) > 1.8, summary
            if case in ("steady", "start"):
                assert int(summary["presented"]) >= 20, summary
            if case != "render":
                assert float(window[0]["gap_ms"]) < 250, window
            if case == "latency":
                inflight = [fields(line) for line in result.stdout.splitlines() if line.startswith("audio-inflight ")]
                assert len(inflight) == 1 and float(inflight[0]["held_advance_s"]) >= 0.09, result.stdout
            print(f"{case}: recoveries={events} completed={completed} cancelled={cancelled} "
                  f"discarded={summary['rebuffer_discarded']} poll_gap_ms={window[0]['gap_ms']} "
                  f"quit_ms={window[0]['quit_ms']}", flush=True)
    print("decoder recovery, controls, EOF, rendering exclusion and bounded frame ownership passed")


if __name__ == "__main__":
    main()
