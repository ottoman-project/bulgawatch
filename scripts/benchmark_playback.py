#!/usr/bin/env python3
"""Run the real player with native window/audio devices and save reproducible measurements."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import shutil
import subprocess
import time

from test_diagnostics import fields, reports

CASES = {
    '1080p60': (1920, 1080, 60, 8, False),
    '4k30': (3840, 2160, 30, 8, False),
    '4k60': (3840, 2160, 60, 8, False),
    '4k60-10bit': (3840, 2160, 60, 10, False),
    '4k60-pq': (3840, 2160, 60, 10, True),
}


def probe(ffprobe, media):
    result = subprocess.run([ffprobe, '-v', 'error', '-show_streams', '-show_format', '-of', 'json', str(media)],
                            text=True, capture_output=True, check=True, timeout=30)
    data = json.loads(result.stdout)
    videos = [s for s in data['streams'] if s['codec_type'] == 'video']
    if not videos:
        raise ValueError(f'No video stream: {media}')
    return data, videos[0]


def fixture(ffmpeg, ffprobe, directory, name, seconds):
    width, height, fps, depth, hdr = CASES[name]
    duration = seconds + 12
    media = directory / f'v2-{name}-{duration}s.mkv'
    if not media.exists():
        temporary = media.with_suffix('.partial.mkv')
        fmt = 'yuv420p' if depth == 8 else 'yuv420p10le'
        primaries, transfer, matrix = ('bt2020', 'smpte2084', 'bt2020nc') if hdr else ('bt709', 'bt709', 'bt709')
        command = [ffmpeg, '-nostdin', '-hide_banner', '-v', 'error', '-y', '-filter_threads', '2',
                   '-f', 'lavfi', '-i', f'testsrc2=size={width}x{height}:rate={fps}:duration={duration}',
                   '-f', 'lavfi', '-i', 'anullsrc=r=48000:cl=stereo', '-t', str(duration),
                   '-vf', f'format={fmt},setparams=range=limited:color_primaries={primaries}:color_trc={transfer}:colorspace={matrix}',
                   '-c:v', 'libx264', '-preset', 'ultrafast', '-crf', '20',
                   '-threads', '4', '-bf', '3', '-g', str(fps * 2), '-pix_fmt', fmt,
                   '-color_range', 'tv', '-color_primaries', primaries, '-color_trc', transfer,
                   '-colorspace', matrix, '-c:a', 'pcm_s16le', str(temporary)]
        print(f'Generating {name}: {duration}s, {width}x{height}@{fps}, {depth}-bit', flush=True)
        with media.with_suffix('.encode.log').open('w') as log:
            subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=max(180, duration * 20))
        temporary.replace(media)
        media.with_suffix('.command.json').write_text(json.dumps(command, indent=2) + '\n')
    data, video = probe(ffprobe, media)
    assert (video['width'], video['height']) == (width, height), video
    assert video['pix_fmt'] == ('yuv420p' if depth == 8 else 'yuv420p10le'), video
    assert video.get('color_transfer') == ('smpte2084' if hdr else 'bt709'), video
    assert float(data['format']['duration']) >= duration - .1, data['format']
    return media, data, video


def vp8_fixture(ffmpeg, ffprobe, directory, motion, seconds):
    duration = seconds + 12
    path = directory / f'vp8-v1-{motion}-{duration}s.webm'
    if not path.exists():
        source = 'testsrc2' if motion == 'high' else 'smptebars'
        temporary = path.with_suffix('.partial.webm')
        command = [ffmpeg, '-nostdin', '-v', 'error', '-y', '-f', 'lavfi', '-i',
                   f'{source}=size=1920x1080:rate=60', '-t', str(duration), '-c:v', 'libvpx',
                   '-threads', '4', '-deadline', 'realtime', '-cpu-used', '6', '-slices', '4',
                   '-b:v', '8M', '-g', '120', str(temporary)]
        subprocess.run(command, check=True, timeout=max(180, duration * 20))
        temporary.replace(path)
        path.with_suffix('.command.json').write_text(json.dumps(command, indent=2) + '\n')
    data, video = probe(ffprobe, path)
    if (video['codec_name'], video['width'], video['height'], video['r_frame_rate']) != ('vp8', 1920, 1080, '60/1'):
        raise ValueError(f'Unexpected VP8 fixture: {video}')
    if len(data['streams']) != 1 or float(data['format'].get('duration', 0)) < duration - .1:
        raise ValueError(f'Expected {duration} seconds of video-only VP8 in {path}')
    return path, data, video


VP9_FORMATS = ('yuv420p', 'yuv444p', 'yuv420p10le', 'yuv444p12le')


def vp9_fixture(ffmpeg, ffprobe, directory, profile, seconds):
    duration = seconds + 12
    fmt = VP9_FORMATS[profile]
    path = directory / f'vp9-p{profile}-{fmt}-{duration}s.webm'
    if not path.exists():
        temporary = path.with_suffix('.partial.webm')
        command = [ffmpeg, '-nostdin', '-v', 'error', '-y', '-f', 'lavfi', '-i',
                   'testsrc2=size=1920x1080:rate=60', '-t', str(duration), '-c:v', 'libvpx-vp9',
                   '-pix_fmt', fmt, '-profile:v', str(profile), '-threads', '4',
                   '-deadline', 'realtime', '-cpu-used', '8', '-tile-columns', '2', '-row-mt', '1',
                   '-b:v', '8M', '-g', '120', str(temporary)]
        subprocess.run(command, check=True, timeout=max(300, duration * 30))
        temporary.replace(path)
        path.with_suffix('.command.json').write_text(json.dumps(command, indent=2) + '\n')
    data, video = probe(ffprobe, path)
    if ((video['codec_name'], video['pix_fmt'], video['width'], video['height'], video['r_frame_rate'])
            != ('vp9', fmt, 1920, 1080, '60/1') or len(data['streams']) != 1
            or float(data['format'].get('duration', 0)) < duration - .1):
        raise ValueError(f'Unexpected VP9 fixture in {path}')
    return path, data, video


def av1_fixture(ffmpeg, ffprobe, directory, kind, seconds):
    duration = seconds + 12
    path = directory / f'av1-v1-{kind}-{duration}s.webm'
    if not path.exists():
        temporary = path.with_suffix('.partial.webm')
        # The noise filter works on 8-bit samples, so it comes before the conversion.
        noise = 'noise=alls=12:allf=t,' if kind == 'grain' else ''
        command = [ffmpeg, '-nostdin', '-v', 'error', '-y', '-f', 'lavfi', '-i',
                   'testsrc2=size=3840x2160:rate=60', '-t', str(duration), '-vf', f'{noise}format=yuv420p10le',
                   '-c:v', 'libsvtav1', '-preset', '11', '-b:v', '20M', '-g', '120',
                   '-svtav1-params', f'film-grain={10 if kind == "grain" else 0}', str(temporary)]
        subprocess.run(command, check=True, timeout=max(600, duration * 60), env={**os.environ, 'SVT_LOG': '1'})
        temporary.replace(path)
        path.with_suffix('.command.json').write_text(json.dumps(command, indent=2) + '\n')
    data, video = probe(ffprobe, path)
    if ((video['codec_name'], video['pix_fmt'], video['width'], video['height'], video['r_frame_rate'])
            != ('av1', 'yuv420p10le', 3840, 2160, '60/1') or len(data['streams']) != 1
            or float(data['format'].get('duration', 0)) < duration - .1):
        raise ValueError(f'Unexpected AV1 fixture in {path}')
    return path, data, video


def summary(stdout, stderr, returncode, controls, seconds, width, height, gpu_frames=2, video_only=False):
    result = type('Result', (), {'stdout': stdout, 'stderr': stderr})()
    if returncode:
        raise ValueError(f'Player exited with status {returncode}')
    stats, rows = reports(result)
    native = [fields(line) for line in stderr.splitlines() if line.startswith('[benchmark] ')]
    starts = [r for r in native if r['section'] == 'start']
    finals = [r for r in native if r['section'] == 'final']
    actions = [r for r in native if r['section'] == 'control']
    if len(starts) != 1 or len(finals) != 1:
        raise ValueError('Missing native benchmark records; use playback_benchmark, not a fake-device binary')
    start, final = starts[0], finals[0]
    for row in native:
        if row['section'] in ('error', 'missed'):
            reason = row.get('reason') or row.get('action') or row['section']
            raise ValueError(f'Native benchmark reported {reason}')
    if final['deadline'] != '1' or float(final['elapsed_s']) < seconds:
        raise ValueError('Run cancelled or ended before the requested observation interval')
    if not float(final['elapsed_s']) - .25 <= float(stats['elapsed_s']) <= float(final['elapsed_s']) + float(start['startup_ms']) / 1000 + 1:
        raise ValueError('Player and native elapsed clocks disagree; possible system sleep')
    if (int(start['output_width']), int(start['output_height'])) != (width, height):
        raise ValueError(f'AppKit did not provide the requested drawable size: {start}')
    if stats['video_ended'] == 'true' or int(stats['presented']) < 2:
        raise ValueError('Insufficient video for the observation interval')
    expected = ['resize-small', 'resize-restore', 'seek-forward', 'seek-back', 'speed-up', 'speed-reset'] if controls else []
    if [r['action'] for r in actions] != expected or int(final['controls_completed']) != len(expected):
        raise ValueError('Not all scripted controls completed')
    if int(stats['seeks']) != (2 if controls else 0) or int(stats['rate_changes']) != (2 if controls else 0):
        raise ValueError('Unexpected transport input during the benchmark')
    if int(stats['video_generation']) != int(stats['seeks']):
        raise ValueError('Video decoding restarted outside a seek')
    if stats['paused'] != 'false' or int(stats['seek_failed']):
        raise ValueError('Playback paused or a seek failed')
    if int(final['presents']) != int(stats['presented']) or int(final['redraws']) != int(stats['redraws']):
        raise ValueError('Native and player frame counters disagree')
    submissions = int(stats['presented']) + int(stats['redraws'])
    if any(int(stats[f'{stage}_samples']) != submissions for stage in ('encode', 'submit')):
        raise ValueError('Native command counts disagree with successful presentations/redraws')
    if int(stats['wait_samples']) != 0:
        raise ValueError('Window rendering blocked for GPU completion')
    if not 0 <= int(stats['gpu_in_flight']) <= int(stats['gpu_in_flight_peak']) <= 2:
        raise ValueError('Unbounded GPU submissions')
    if int(stats['gpu_completed']) + int(stats['gpu_in_flight']) != submissions:
        raise ValueError('GPU completion accounting disagrees with submissions')
    if int(final['shown_frames']) + int(final['shown_redraws']) != int(stats['gpu_shown']):
        raise ValueError('Native completion counters disagree')
    if int(stats['gpu_frame_limit']) != gpu_frames or int(stats['gpu_in_flight_peak']) > gpu_frames:
        raise ValueError('Requested GPU frame limit was not respected')
    if stats['display_enabled'] != '1' or int(stats['display_presented']) == 0:
        raise ValueError('Actual display feedback unavailable')
    if int(stats['display_invalid']) or int(stats['display_untracked']):
        raise ValueError('Actual display feedback incomplete or invalid')
    if int(stats['display_requests']) != int(stats['gpu_shown']):
        raise ValueError('Presentation requests and display-feedback registrations disagree')
    if int(stats['gpu_samples']) > int(stats['gpu_completed']):
        raise ValueError('GPU samples include commands without a presentation/redraw')
    if int(stats['gpu_samples']) <= 0 or not int(stats['presented']) <= int(stats['upload_samples']) <= int(stats['present_calls']):
        raise ValueError('Native GPU/upload measurements unavailable')
    if video_only:
        if stats['state'] != 'absent' or int(stats['completion_av_samples']):
            raise ValueError('Expected video-only playback')
    elif stats['state'] not in ('playing', 'ended') or int(stats['completion_av_samples']) == 0 or float(stats['position_s']) <= 0:
        raise ValueError('Native audio playback/A-V observations unavailable')
    if final['rss_valid'] != '1' or int(final['rss_peak_bytes']) <= 0:
        raise ValueError('Native resident-memory measurement unavailable')
    if controls:
        for row, size in zip(actions[:2], [(width // 2, height // 2), (width, height)]):
            assert (int(row['output_width']), int(row['output_height'])) == size, row
    for row in native:
        for key, value in row.items():
            if key.endswith(('_ms', '_s')) and not math.isfinite(float(value)):
                raise ValueError(f'Invalid benchmark metric: {key}')
    presented, dropped = int(stats['presented']), int(stats['late_dropped'])
    return {'status': 'completed', 'stats': stats, 'native': final, 'start': start, 'controls': actions,
            'observed_fps': (int(final['shown_frames']) - 1) / float(final['elapsed_s']),
            'displayed_fps': max(0, int(stats['display_video']) - 1) / float(final['elapsed_s']),
            'late_drop_percent': 100 * dropped / (presented + dropped),
            'periodic_reports': sum(r['kind'] == 'periodic' and r['section'] == 'video' for r in rows)}


def passes_gate(record):
    return (record['displayed_fps'] >= 59.5 and int(record['stats']['late_dropped']) == 0
            and int(record['stats']['rebuffer_events']) == 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', required=True, help='build/<provider>/playback_benchmark (opens real windows)')
    parser.add_argument('--ffmpeg', default=shutil.which('ffmpeg') or shutil.which('ffmpeg', path='/opt/homebrew/bin:/usr/local/bin'))
    parser.add_argument('--ffprobe', default=shutil.which('ffprobe') or shutil.which('ffprobe', path='/opt/homebrew/bin:/usr/local/bin'))
    media = parser.add_mutually_exclusive_group()
    media.add_argument('--vp9', choices=('0', '1', '2', '3', 'all'), help='native VP9 profile to benchmark at 1080p60')
    media.add_argument('--av1', choices=('plain', 'grain', 'both'), help='native video-only 4K60 10-bit AV1, without or with film grain')
    media.add_argument('--vp8', choices=('low', 'high', 'both'), help='native video-only 1080p60 release benchmark')
    media.add_argument('--case', choices=CASES, action='append', help='default: all generated cases')
    media.add_argument('--file', type=Path, help='benchmark an existing local media file with audio')
    parser.add_argument('--media-engine', choices=('auto', 'native'), default='auto', help='engine for --case and --file')
    parser.add_argument('--seconds', type=int, default=30, help='seconds after first presentation (5..3600)')
    parser.add_argument('--gpu-frames', type=int, choices=(1,2), default=2)
    parser.add_argument('--quality', choices=['compatibility', 'quality', 'both'], default='both')
    parser.add_argument('--scenario', choices=['steady', 'controls', 'both'], default='steady')
    parser.add_argument('--fixtures', type=Path, default=Path('build/playback-fixtures'))
    parser.add_argument('--output', type=Path, default=None)
    args = parser.parse_args()
    if not 5 <= args.seconds <= 3600:
        parser.error('--seconds must be between 5 and 3600')
    if not args.ffprobe or (not args.file and not args.ffmpeg):
        parser.error('ffmpeg and ffprobe are required for generated fixtures')
    direct = next((codec for codec in ('vp8', 'vp9', 'av1') if getattr(args, codec)), None)
    binary = Path(args.binary).resolve(strict=True)
    output = args.output or Path('build/playback-performance') / datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
    output.mkdir(parents=True, exist_ok=False)
    args.fixtures.mkdir(parents=True, exist_ok=True)
    manifest = {'schema': 2, 'created_utc': datetime.now(timezone.utc).isoformat(), 'system': platform.platform(), 'cpu_count': os.cpu_count(),
                'binary': str(binary), 'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
                'seconds': args.seconds, 'runs': []}
    (output / 'results.json').write_text(json.dumps(manifest, indent=2) + '\n')
    inputs = []
    if args.vp9:
        for profile in (range(4) if args.vp9 == 'all' else (int(args.vp9),)):
            inputs.append((f'vp9-p{profile}', *vp9_fixture(args.ffmpeg, args.ffprobe, args.fixtures, profile, args.seconds)))
    elif args.av1:
        for kind in (('plain', 'grain') if args.av1 == 'both' else (args.av1,)):
            inputs.append((f'av1-{kind}', *av1_fixture(args.ffmpeg, args.ffprobe, args.fixtures, kind, args.seconds)))
    elif args.vp8:
        for motion in (('low', 'high') if args.vp8 == 'both' else (args.vp8,)):
            inputs.append((f'vp8-{motion}', *vp8_fixture(args.ffmpeg, args.ffprobe, args.fixtures, motion, args.seconds)))
    elif args.file:
        data, video = probe(args.ffprobe, args.file)
        if not any(s['codec_type'] == 'audio' for s in data['streams']):
            parser.error('--file requires an audio stream for A/V measurements')
        if float(data['format'].get('duration', 0)) < args.seconds + 12:
            parser.error('--file must contain at least --seconds + 12 seconds of media')
        inputs.append(('file', args.file.resolve(), data, video))
    else:
        for name in args.case or CASES:
            inputs.append((name, *fixture(args.ffmpeg, args.ffprobe, args.fixtures, name, args.seconds)))
    qualities = ['compatibility', 'quality'] if args.quality == 'both' else [args.quality]
    scenarios = ['steady', 'controls'] if args.scenario == 'both' else [args.scenario]
    for name, path, metadata, video in inputs:
        for quality in qualities:
            for scenario in scenarios:
                label = f'{name}-{quality}-{scenario}-gpu{args.gpu_frames}'
                command = [str(binary), '--stats', '--osd', 'no', '--config', 'no', '--resume', 'no', '--render-quality', quality, '--gpu-frames', str(args.gpu_frames)]
                if direct:
                    command += ['--media-engine', 'native', '--video-only']
                elif args.media_engine != 'auto':
                    command += ['--media-engine', args.media_engine]
                if video.get('color_transfer') in ('smpte2084', 'arib-std-b67'):
                    command += ['--hdr', 'tone-map']
                command += [str(path)]
                environment = {k: v for k, v in os.environ.items() if not k.startswith(('BULGAWATCH_TEST_', 'BULGAWATCH_BENCHMARK_'))}
                environment.update(BULGAWATCH_BENCHMARK_SECONDS=str(args.seconds), BULGAWATCH_BENCHMARK_WIDTH=str(video['width']),
                                   BULGAWATCH_BENCHMARK_HEIGHT=str(video['height']), BULGAWATCH_BENCHMARK_CONTROLS=str(int(scenario == 'controls')))
                print(f'Running {label} ({args.seconds}s)', flush=True)
                started = time.monotonic()
                record = {'case': label, 'command': command, 'media': metadata, 'status': 'failed', 'load_average_start': os.getloadavg()}
                try:
                    with (output / f'{label}.stdout.log').open('w') as stdout, (output / f'{label}.stderr.log').open('w') as stderr:
                        result = subprocess.run(command, stdout=stdout, stderr=stderr, env=environment,
                                                timeout=args.seconds + 45, check=False)
                    record.update(summary((output / f'{label}.stdout.log').read_text(), (output / f'{label}.stderr.log').read_text(),
                                          result.returncode, scenario == 'controls', args.seconds, video['width'], video['height'], args.gpu_frames, video_only=bool(direct)))
                    if direct and scenario == 'steady' and args.seconds >= 30:
                        record[f'{direct}_gate_passed'] = passes_gate(record)
                except (ValueError, AssertionError, subprocess.TimeoutExpired) as error:
                    record['error'] = str(error)
                record['wall_seconds'] = time.monotonic() - started
                record['load_average_end'] = os.getloadavg()
                manifest['runs'].append(record)
                (output / 'results.json').write_text(json.dumps(manifest, indent=2) + '\n')
                if record['status'] != 'completed':
                    if direct:
                        print(f'{label} failed: {record["error"]}', flush=True)
                        continue
                    raise SystemExit(f'{label} failed: {record["error"]}; logs: {output}')
                stats = record['stats']
                print(f'Completed {label}: requested={record["observed_fps"]:.2f} fps, displayed={record["displayed_fps"]:.2f} fps, '
                      f'skipped={stats["display_skipped"]}, late={record["late_drop_percent"]:.2f}%, '
                      f'present={float(stats["present_success_avg_ms"]):.2f}ms, GPU={float(stats["gpu_avg_ms"]):.2f}ms, '
                      f'drawable max={float(stats["drawable_max_ms"]):.2f}ms, completion max={float(stats["completion_max_ms"]):.2f}ms, misses={stats["drawable_misses"]}, '
                      f'completion A/V max={float(stats["completion_av_abs_max_ms"]):.2f}ms, '
                      f'display latency={float(stats["display_latency_avg_ms"]):.2f}ms, display jitter={float(stats["display_jitter_avg_ms"]):.2f}ms, '
                      f'RSS peak={int(record["native"]["rss_peak_bytes"])/1048576:.1f}MiB', flush=True)
    print(f'Results: {output / "results.json"}')
    if any(run['status'] != 'completed' or (direct and run.get(f'{direct}_gate_passed') is False) for run in manifest['runs']):
        raise SystemExit('Playback gate missed')


if __name__ == '__main__':
    main()
