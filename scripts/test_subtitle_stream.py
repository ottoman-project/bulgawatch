#!/usr/bin/env python3
"""Subtitles that load during playback, files beside the video, and switching tracks."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import threading
import time


def stamp(seconds):
    whole = int(seconds)
    return f'{whole // 3600:02}:{whole // 60 % 60:02}:{whole % 60:02},{round((seconds - whole) * 1000):03}'


def cue(number, start, end, text):
    return f'{number}\n{stamp(start)} --> {stamp(end)}\n{text}\n\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    parser.add_argument('--probe', action='append', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-subtitles-') as directory:
        root = Path(directory)
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, expected=0, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=60,
                                    env=dict(env, **extra))
            assert result.returncode == expected, (command, result.returncode, result.stdout, result.stderr)
            return result

        def ffmpeg(*options):
            run([args.ffmpeg, '-v', 'error', '-y', *options])

        def ink(actions, *options):
            result = run([args.player, '--video-only', *options], BULGAWATCH_TEST_RESUME=actions)
            return [int(v) for v in re.findall(r'overlay ink=(\d+)', result.stdout)], result

        def whole(name, text):
            file = root / name
            file.write_text(cue(1, 0, 400, text))
            return file
        clip = root / 'film' / 'Film.mkv'
        clip.parent.mkdir()
        one, other = whole('one.srt', 'I'), whole('other.srt', 'WWWW')
        ffmpeg('-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=8:duration=400', '-i', one, '-i', other,
               '-map', '0', '-map', '1', '-map', '2', '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '16',
               '-c:s', 'srt', '-metadata:s:s:0', 'language=eng', '-metadata:s:s:1', 'language=ger', clip)
        off = ['--resume', 'no']
        (first,), _ = ink('wo', *off, '--sid', '1', clip)
        (second,), _ = ink('wo', *off, '--sid', '2', clip)
        assert 0 < first < second, (first, second)

        def film(name):
            copy = root / name / clip.name
            copy.parent.mkdir()
            shutil.copy(clip, copy)
            return copy

        def out_of_order():
            picture, captions = root / 'picture.mp4', root / 'captions.srt'
            ffmpeg('-f', 'lavfi', '-i', 'testsrc=size=64x36:rate=5:duration=600', '-c:v', 'libx264',
                   '-preset', 'ultrafast', '-g', '25', picture)
            rows = [(i * 1.5, 8 if i % 25 == 0 else 1.2, k) for i in range(400) for k in range(2 if i % 10 == 0 else 1)]
            captions.write_text(''.join(cue(n + 1, start, start + length, f'Cue {n} {k}')
                                        for n, (start, length, k) in enumerate(rows)))
            two, mp4, live = root / 'two.mkv', root / 'text.mp4', root / 'live.mkv'
            ffmpeg('-i', picture, '-i', captions, '-i', captions, '-map', '0', '-map', '1', '-map', '2',
                   '-c:v', 'copy', '-c:s', 'srt', two)
            ffmpeg('-i', picture, '-i', captions, '-map', '0', '-map', '1', '-c:v', 'copy', '-c:s', 'mov_text', mp4)
            ffmpeg('-i', two, '-map', '0', '-c', 'copy', '-live', '1', live)
            for probe in args.probe:
                for file, stream, indexed in ((two, 1, 1), (two, 2, 1), (mp4, 1, 1), (live, 1, 0)):
                    assert 'streamed subtitles passed' in run([probe, file, stream, indexed]).stdout
                print('PASS', Path(probe).name)

        def switching():
            clip = film('switching')
            assert ink('wo', *off, clip)[0] == [0]
            assert ink('owswowswowswowswo', *off, clip)[0][1:] == [first, second, 0, first]
            assert ink('wo', *off, '--sub-lang', 'de', clip)[0] == [second]
            print('PASS switching embedded tracks')

        def files_beside():
            clip = film('beside')
            plain, french = clip.with_name('Film.srt'), clip.with_name('Film.fr.srt')
            plain.write_text(cue(1, 0, 400, 'MMMMMMMM'))
            clip.with_name('Film 2.srt').write_text(cue(1, 0, 400, 'Another film'))
            (beside,), _ = ink('wo', *off, clip)
            assert beside > second, (beside, second)
            assert ink('wo', *off, '--sub-auto', 'no', clip)[0] == [0]
            assert ink('wo', *off, '--sid', 'no', clip)[0] == [0]
            assert ink('wo', *off, '--sid', '1', clip)[0] == [first]
            assert ink('wswowswowswowswo', *off, clip)[0] == [0, first, second, beside]
            plain.rename(french)
            assert ink('wo', *off, clip)[0] == [beside]
            assert ink('wo', *off, '--sub-lang', 'en', clip)[0] == [first]
            assert ink('wo', *off, '--sub-lang', 'fr', clip)[0] == [beside]
            assert ink('wowswowswowswowswowswo', *off, '--sub-file', other, clip)[0] == [second, beside, 0, first, second, second]
            french.write_text('not subtitles')
            shown, result = ink('wo', *off, clip)
            assert shown == [0], result
            french.unlink()
            run([args.player, '--sub-auto', 'maybe', clip], 2)
            print('PASS subtitle files beside the video')

        def remembered():
            clip = film('remembered')
            plain = clip.with_name('Film.srt')
            minute = 'f' * 14
            ink(minute + 'swsw', clip)
            assert ink('wo', clip)[0] == [second]
            ink('sw', clip)
            plain.write_text(cue(1, 0, 400, 'MMMMMMMM'))
            assert ink('wo', clip)[0] == [0]
            plain.unlink()
            print('PASS remembered choice')

        def slow_source():
            slow = root / 'slow.mkv'
            numbered = root / 'numbered.srt'
            numbered.write_text(''.join(cue(i + 1, i, i + 0.99, f'Number {i}') for i in range(100)))
            ffmpeg('-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=100', '-i', numbered, '-map', '0', '-map', '1',
                   '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '24', '-b:v', '1600k', '-minrate', '1600k',
                   '-maxrate', '1600k', '-bufsize', '1600k', '-x264-params', 'nal-hrd=cbr', '-c:s', 'srt', slow)
            data = slow.read_bytes()
            rate = len(data) / 12

            class Handler(BaseHTTPRequestHandler):
                def log_message(self, *_):
                    pass

                def do_GET(self):
                    value = self.headers.get('Range', '')
                    start = int(value[6:].split('-', 1)[0]) if value.startswith('bytes=') else 0
                    self.send_response(206 if value else 200)
                    self.send_header('Accept-Ranges', 'bytes')
                    self.send_header('Content-Length', str(len(data) - start))
                    if value:
                        self.send_header('Content-Range', f'bytes {start}-{len(data) - 1}/{len(data)}')
                    self.end_headers()
                    try:
                        for offset in range(start, len(data), 32768):
                            self.wfile.write(data[offset:offset + 32768])
                            time.sleep(32768 / rate)
                    except (BrokenPipeError, ConnectionResetError):
                        pass

            server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
            server.daemon_threads = True
            threading.Thread(target=server.serve_forever, daemon=True).start()
            try:
                address = f'http://127.0.0.1:{server.server_port}/slow.mkv'
                before = time.monotonic()
                shown, _ = ink('wo', *off, '--sid', '1', address)
                elapsed = time.monotonic() - before
                assert shown[0] > 0 and elapsed < 9, (shown, elapsed)
                print(f'PASS playback starts while subtitles load ({elapsed:.1f} s)')
                before = time.monotonic()
                shown, _ = ink('ffffffffffwwo', *off, '--sid', '1', address)
                elapsed = time.monotonic() - before
                assert shown[0] > 0 and elapsed < 11, (shown, elapsed)
                print(f'PASS seeking ahead of the reader ({elapsed:.1f} s)')
            finally:
                server.shutdown()
                server.server_close()

        with ThreadPoolExecutor(4) as pool:
            jobs = [pool.submit(job) for job in (out_of_order, files_beside, remembered, slow_source, switching)]
            for job in jobs:
                job.result()


if __name__ == '__main__':
    main()
