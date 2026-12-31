#!/usr/bin/env python3
"""Validate playback statistics against real decode and independently counted fake devices."""
import argparse
import math
import os
from pathlib import Path
import subprocess
import tempfile


def run(command, expected=0, **kwargs):
    result = subprocess.run([str(value) for value in command], capture_output=True, text=True,
                            timeout=kwargs.pop("timeout", 25), **kwargs)
    assert result.returncode == expected, (command, result.returncode, result.stdout, result.stderr)
    return result


def fields(line):
    return dict(part.split("=", 1) for part in line.split() if "=" in part)


def reports(result):
    rows = [fields(line) for line in result.stderr.splitlines() if line.startswith("[stats] ")]
    assert rows and len(rows) % 5 == 0, result.stderr
    expected_sections = ["video", "timing", "audio", "sync", "render"]
    for offset in range(0, len(rows), 5):
        group = rows[offset:offset + 5]
        assert [row["section"] for row in group] == expected_sections, group
        assert len({row["kind"] for row in group}) == 1, group
    final = [row for row in rows if row["kind"] == "final"]
    assert len(final) == 5 and rows[-5:] == final, rows
    periods = [float(row["elapsed_s"]) for row in rows if row["section"] == "video" and row["kind"] == "periodic"]
    assert all(b - a >= 0.999 for a, b in zip(periods, periods[1:])), periods
    summary = {}
    for row in final:
        summary.update(row)
    for key, value in summary.items():
        if value == "unavailable":
            assert key in ("gpu_avg_ms", "gpu_max_ms") and summary["gpu_samples"] == "0"
        elif key.endswith(("_ms", "_s")):
            assert math.isfinite(float(value)), (key, value)
    assert int(summary["decoded"]) == sum(int(summary[k]) for k in
        ("presented", "late_dropped", "seek_discarded", "rebuffer_discarded", "pending")), summary
    assert int(summary["rebuffer_events"]) == int(summary["rebuffer_completed"]) + int(summary["rebuffer_cancelled"]) + (summary["rebuffer_active"] == "true"), summary
    assert 0 <= float(summary["rebuffer_avg_ms"]) <= float(summary["rebuffer_max_ms"]) + 1e-6, summary
    assert int(summary["decode_calls"]) >= int(summary["worker_decoded"]) >= int(summary["decoded"]), summary
    assert int(summary["worker_decoded"]) == sum(int(summary[k]) for k in
        ("decoded", "worker_invalidated", "worker_preroll", "video_queued")), summary
    assert 0 <= int(summary["video_queued"]) <= int(summary["video_peak_frames"]) <= 8, summary
    assert 0 <= int(summary["video_bytes"]) <= int(summary["video_peak_bytes"]) <= 64 * 1024 * 1024, summary
    assert int(summary["producer_waits"]) >= 0 and int(summary["consumer_waits"]) >= 0, summary
    assert int(summary["frame_allocations"]) + int(summary["frame_reuses"]) == int(summary["frame_copy_calls"]), summary
    assert int(summary["frame_allocations"]) == int(summary["frame_frees"]) + int(summary["frame_storage_buffers"]), summary
    assert int(summary["frame_copy_calls"]) <= int(summary["worker_decoded"]), summary
    assert 0 <= int(summary["frame_cached_bytes"]) <= int(summary["frame_storage_bytes"]) <= int(summary["frame_storage_peak_bytes"]) <= 192 * 1024 * 1024, summary
    assert 0 <= int(summary["frame_cached_buffers"]) <= 10, summary
    assert int(summary["frame_storage_bytes"]) >= int(summary["video_bytes"]), summary
    assert summary["frame_cached_bytes"] == summary["frame_cached_buffers"] == "0", summary
    for stage in ("frame_alloc", "frame_copy"):
        assert 0 <= float(summary[f"{stage}_avg_ms"]) <= float(summary[f"{stage}_max_ms"]) + 1e-6, summary
    assert 0 <= float(summary["decode_avg_ms"]) <= float(summary["decode_max_ms"]) + 1e-6
    assert 0 <= float(summary["present_avg_ms"]) <= float(summary["present_max_ms"]) + 1e-6
    assert 0 <= float(summary["present_success_avg_ms"]) <= float(summary["present_success_max_ms"]) + 1e-6
    assert 0 <= int(summary["interval_samples"]) <= max(0, int(summary["presented"]) - 1), summary
    assert 0 <= int(summary["jitter_over_8ms"]) <= int(summary["interval_samples"]), summary
    assert 0 <= float(summary["jitter_avg_ms"]) <= float(summary["jitter_max_ms"]) + 1e-6
    assert 0 <= float(summary["interval_avg_ms"]) <= float(summary["interval_max_ms"]) + 1e-6
    assert 0 <= float(summary["upload_avg_ms"]) <= float(summary["upload_max_ms"]) + 1e-6
    assert 0 <= int(summary["completion_av_samples"]) <= int(summary["presented"]), summary
    assert 0 <= int(summary["present_deferred"]) <= int(summary["present_calls"]) - int(summary["presented"]), summary
    assert int(summary["redraw_deferred"]) >= 0, summary
    for stage in ('drawable', 'encode', 'submit', 'wait', 'completion'):
        assert 0 <= float(summary[f'{stage}_avg_ms']) <= float(summary[f'{stage}_max_ms']) + 1e-6, summary
        assert int(summary[f'{stage}_samples']) >= 0, summary
    assert 0 <= int(summary['drawable_misses']) <= int(summary['drawable_samples']), summary
    assert summary['drawable_pending'] in ('0', '1'), summary
    assert int(summary['drawable_stale']) >= 0 and int(summary['surface_skips']) >= 0, summary
    assert summary['encode_samples'] == summary['submit_samples'], summary
    assert int(summary['wait_samples']) in (0, int(summary['submit_samples'])), summary
    assert 0 <= int(summary['gpu_in_flight']) <= int(summary['gpu_in_flight_peak']) <= 2, summary
    assert int(summary['submit_samples']) == int(summary['gpu_completed']) + int(summary['gpu_in_flight']), summary
    assert int(summary['gpu_completed']) == sum(int(summary[k]) for k in ('gpu_shown', 'gpu_stale', 'gpu_failed')), summary
    d = lambda name: int(summary['display_' + name])
    assert 0 <= int(summary['gpu_frame_limit']) <= 2, summary
    assert d('requests') == sum(d(k) for k in ('presented','skipped','invalid','pending','untracked')), summary
    assert 0 <= d('video') <= d('presented') and 0 <= d('pending') <= 8, summary
    assert d('stale') <= d('presented') + d('skipped') + d('invalid'), summary
    assert d('interval_samples') <= max(0, d('video') - 1), summary
    assert d('jitter_over_8ms') <= d('interval_samples'), summary
    for stage in ('latency','gpu','interval','jitter'):
        assert 0 <= float(summary[f'display_{stage}_avg_ms']) <= float(summary[f'display_{stage}_max_ms']) + 1e-6, summary
    assert 0 <= float(summary["queued_ms"]) <= 2000, summary
    assert float(summary["queue_peak_ms"]) <= 2000, summary
    assert int(summary["underrun_callbacks"]) <= int(summary["underrun_frames"]), summary
    window = [fields(line) for line in result.stdout.splitlines() if line.startswith("diagnostics-window ")]
    if window:
        assert len(window) == 1
        for metric, counter in (("presented", "presents"), ("redraws", "redraws"), ("present_calls", "attempts")):
            assert int(summary[metric]) == int(window[0][counter]), (metric, summary, window)
    return summary, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    parser.add_argument("--binary", required=True)
    parser.add_argument("--session", action="append", required=True)
    parser.add_argument("--soak-seconds", type=int, default=30,
                        help="Length of the continuous-playback check; 0 skips it (default: 30)")
    args = parser.parse_args()
    if args.soak_seconds != 0 and not 3 <= args.soak_seconds <= 3600:
        parser.error("--soak-seconds must be 0 or between 3 and 3600")
    binary = Path(args.binary).resolve()
    base_env = {key: value for key, value in os.environ.items() if not key.startswith("BULGAWATCH_TEST_")}
    for options in (["--stats", "--stats"], ["--stats", "--probe"], ["--list-tracks", "--stats"]):
        result = run([binary, *options, "unused.mp4"], expected=2)
        assert "[stats]" not in result.stderr
    assert "--stats" in run([binary, "--help"]).stdout

    with tempfile.TemporaryDirectory(prefix="bulgawatch-diagnostics-") as directory:
        root = Path(directory)
        av, video = root / "clip.mkv", root / "video.mp4"
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=320x180:rate=24:duration=3",
             "-f", "lavfi", "-i", "sine=frequency=997:sample_rate=48000:duration=3.003",
             "-c:v", "libx264", "-pix_fmt", "yuv420p", "-bf", "3", "-g", "24", "-c:a", "pcm_s16le", av])
        run([args.ffmpeg, "-v", "error", "-i", av, "-an", "-c:v", "copy", video])

        def play(options, scenario="steady", expected=0, **environment):
            return run([binary, *options], expected=expected,
                       env=dict(base_env, BULGAWATCH_TEST_DIAGNOSTICS=scenario, **environment))

        for options in (["--stats", av], ["--stats", "--video-only", av], ["--stats", video]):
            summary, rows = reports(play(options))
            assert int(summary["decoded"]) == 72 and summary["video_ended"] == "true", summary
            assert int(summary["seek_discarded"]) == 0 and int(summary["seeks"]) == 0, summary
            assert summary["rebuffer_events"] == "0", summary
            assert int(summary["frame_reuses"]) > 0 and int(summary["frame_allocations"]) < 72, summary
            assert int(summary["frame_copy_bytes"]) == 72 * 320 * 180 * 3 // 2, summary
            assert int(summary["underrun_frames"]) == 0, summary
            assert any(row["kind"] == "periodic" for row in rows), rows
            if "--video-only" in options or options[-1] == video:
                assert summary["state"] == "absent" and int(summary["av_samples"]) == 0, summary
                assert int(summary["completion_av_samples"]) == 0, summary
                assert int(summary["late_dropped"]) == 0 and summary["av_valid"] == "false", summary
            else:
                assert summary["state"] == "ended" and int(summary["av_samples"]) > 0, summary
                assert int(summary["completion_av_samples"]) > 0, summary
                assert int(summary["rate"]) == 48000 and float(summary["queue_peak_ms"]) >= 100, summary
            print("PASS steady", options, "decoded", summary["decoded"], "presented", summary["presented"])

        for mode in ([], ["--video-only"]):
            summary, _ = reports(play(["--stats", *mode, av], scenario="seek"))
            assert int(summary["seeks"]) == 20 and int(summary["seek_failed"]) == 0, summary
            assert int(summary["worker_preroll"]) > 0 and int(summary["redraws"]) > 0, summary
            assert int(summary["presented"]) >= 24 and summary["paused"] == "false", summary
            assert int(summary["late_dropped"]) == 0, summary
            if not mode:
                assert int(summary["generation"]) == 20, summary
            print("PASS 20 paused seeks", mode or "A/V", "seek-discarded", summary["seek_discarded"])

        # The video can end before the seek target while audio remains. Releasing
        # on a queued frame alone would deadlock; a later rate change must also
        # use the advancing audio position rather than replay the seek target.
        tail = root / "audio-tail.mkv"
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "testsrc2=size=320x180:rate=24:duration=0.5",
             "-f", "lavfi", "-i", "sine=frequency=997:sample_rate=48000:duration=8",
             "-c:v", "libx264", "-pix_fmt", "yuv420p", "-bf", "3", "-c:a", "pcm_s16le", tail])
        result = play(["--stats", tail], BULGAWATCH_TEST_SEEK_EOF="1")
        summary, _ = reports(result)
        assert summary["seeks"] == summary["video_generation"] == summary["rate_changes"] == "1", summary
        assert summary["generation"] == "2" and summary["state"] == "paused", summary
        assert summary["video_ended"] == summary["paused"] == "true", summary
        assert 7 < float(summary["position_s"]) < 8, summary
        assert summary["late_dropped"] == summary["underrun_frames"] == "0", summary
        assert "seek beyond video EOF released audio" in result.stdout
        print("PASS seek beyond video EOF, live audio tail, rate change and pause")

        summary, _ = reports(play(["--stats", av], scenario="stall"))
        assert float(summary["present_max_ms"]) >= 240 and int(summary["late_dropped"]) > 0, summary
        assert float(summary["av_abs_max_ms"]) > 100, summary
        print("PASS presentation stall", summary["present_max_ms"], "ms; late drops", summary["late_dropped"])

        summary, _ = reports(play(["--stats", av], scenario="fail", expected=1))
        assert int(summary["present_calls"]) == 3 and int(summary["presented"]) == 2, summary
        print("PASS final report after presentation failure")

        summary, _ = reports(play(["--stats", "--video-only", av], scenario="defer"))
        assert summary['present_deferred'] == '5' and summary['redraw_deferred'] == '3', summary
        assert summary['decoded'] == summary['presented'] == '72' and summary['present_calls'] == '77', summary
        print("PASS deferred frame ownership, redraw retry and exact presentation accounting")
        summary, _ = reports(play(["--stats", "--video-only", av], scenario="ready-defer"))
        assert summary['present_deferred'] == '5' and summary['present_calls'] == '77', summary
        assert summary['decoded'] == summary['presented'] == '72', summary
        print("PASS surface readiness retries preserve the pending frame")
        summary, _ = reports(play(["--stats", "--video-only", av], scenario="defer-seek"))
        assert summary['seeks'] == summary['present_deferred'] == summary['seek_discarded'] == '1', summary
        assert summary['presented'] == '72', summary
        print("PASS seek invalidates a deferred frame")
        summary, _ = reports(play(["--stats", "--video-only", av], scenario="defer-quit"))
        assert summary['presented'] == '0' and summary['pending'] == summary['decoded'] == '1', summary
        assert summary['present_deferred'] == '20', summary
        print("PASS cancellation while surface stays unavailable")
        summary, _ = reports(play(["--stats", "--video-only", av], scenario="defer-pause"))
        assert summary['paused'] == 'true' and summary['presented'] == '1' and summary['pending'] == '0', summary
        assert summary['present_deferred'] == '1', summary
        print("PASS pause before the first drawable still presents one preview")
        summary, _ = reports(play(["--stats", "--video-only", av], scenario="seek-defer"))
        assert summary['seeks'] == '20' and summary['redraw_deferred'] == '3', summary
        print("PASS paused seeks with deferred redraws")

        summary, _ = reports(play(["--stats", "--audio-only", av], BULGAWATCH_TEST_AUDIO_STARVE="1"))
        assert int(summary["underrun_frames"]) >= 9600 and int(summary["underrun_callbacks"]) > 0, summary
        assert summary["state"] == "ended" and int(summary["decoded"]) == 0, summary
        print("PASS audio starvation", summary["underrun_frames"], "frames", summary["underrun_callbacks"], "callbacks")
        summary, _ = reports(play(["--stats", "--audio-only", av]))
        assert int(summary["underrun_frames"]) == 0 and summary["state"] == "ended", summary
        print("PASS audio-only EOF padding is not an underrun")
        summary, _ = reports(play(["--stats", "--audio-only", root / "missing.wav"], expected=1))
        assert summary["state"] == "failed" and int(summary["audio_error"]) < 0, summary
        print("PASS final report after audio failure")

        silent = run([binary, "--video-only", av],
                     env=dict(base_env, BULGAWATCH_TEST_NO_SUBTITLES="1"))
        assert "[stats]" not in silent.stderr and "[stats]" not in silent.stdout
        fixture = root / "build/fixtures/edirne-audio.wav"
        fixture.parent.mkdir(parents=True)
        run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "sine=sample_rate=44100:duration=1", fixture])
        for session in args.session:
            result = run([Path(session).resolve()], cwd=root,
                         env=dict(base_env, BULGAWATCH_TEST_AUDIO_STARVE="1"))
            counts = next(fields(line) for line in result.stdout.splitlines() if line.startswith("audio-underruns "))
            assert int(counts["first"]) > 0 and int(counts["second"]) > int(counts["first"]), counts
            assert int(counts["final"]) >= int(counts["second"]), counts
            print("PASS lifetime counters through reset, rapid seeks and shutdown", Path(session).name, counts)

        if args.soak_seconds:
            soak = root / "soak.mkv"
            duration = args.soak_seconds
            run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i",
                 f"testsrc2=size=320x180:rate=24:duration={duration}", "-f", "lavfi", "-i",
                 f"sine=sample_rate=48000:duration={duration}", "-c:v", "libx264", "-pix_fmt", "yuv420p",
                 "-bf", "3", "-g", "24", "-c:a", "pcm_s16le", soak], timeout=max(30, duration))
            result = run([binary, "--stats", soak], timeout=duration + 15,
                         env=dict(base_env, BULGAWATCH_TEST_DIAGNOSTICS="steady"))
            summary, rows = reports(result)
            assert int(summary["decoded"]) == duration * 24 and summary["video_ended"] == "true", summary
            assert int(summary["underrun_frames"]) == 0 and summary["state"] == "ended", summary
            assert sum(row["section"] == "video" and row["kind"] == "periodic" for row in rows) >= duration - 1
            print("PASS continuous playback", duration, "seconds; frames", summary["decoded"],
                  "late drops", summary["late_dropped"], "queue peak ms", summary["queue_peak_ms"])


if __name__ == "__main__":
    main()
