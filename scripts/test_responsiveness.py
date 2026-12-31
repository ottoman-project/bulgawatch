#!/usr/bin/env python3
"""Real libav callback cancellation against a deliberately stalled loopback server."""
import argparse
from collections import Counter
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import socket
import subprocess
import tempfile
import threading
import time


def run(command, **kwargs):
    result = subprocess.run([str(x) for x in command], capture_output=True, text=True,
                            timeout=kwargs.pop('timeout', 15), **kwargs)
    assert result.returncode == 0, (command, result.returncode, result.stdout, result.stderr)
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--probe', action='append', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    probes = [Path(x).resolve() for x in args.probe]
    player = Path(args.player).resolve()
    with tempfile.TemporaryDirectory(prefix='bulgawatch-responsive-') as directory:
        root = Path(directory)
        clip = root / 'clip.mp4'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=10',
             '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=10', '-c:v', 'libx264', '-g', '24',
             '-c:a', 'aac', '-movflags', '+faststart', clip])
        transport = root / 'clip.ts'
        run([args.ffmpeg, '-v', 'error', '-i', clip, '-c', 'copy', '-f', 'mpegts', transport])
        mp4, ts = clip.read_bytes(), transport.read_bytes()
        done = threading.Event()
        requests = Counter()
        lock = threading.Lock()

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_GET(self):
                with lock:
                    requests[self.path] += 1
                    count = requests[self.path]
                blocked = self.path.startswith('/open') or self.path.startswith('/subtitle')
                blocked |= self.path.startswith('/recover') and count == 1
                blocked |= self.path.startswith('/audio-start') and count > 1
                if blocked:
                    self.connection.settimeout(0.1)
                    while not done.is_set():
                        try:
                            if not self.connection.recv(1):
                                return
                        except socket.timeout:
                            continue
                        except OSError:
                            return
                    return
                if self.path.startswith('/delayed'):
                    done.wait(0.2)
                data = ts if self.path.startswith('/read') else mp4
                start = 0
                value = self.headers.get('Range', '')
                if value.startswith('bytes='):
                    start = int(value[6:].split('-', 1)[0])
                stalled_body = self.path.startswith('/read')
                packet_stall = self.path.startswith('/packet-recover') and count == 1
                self.send_response(206 if start else 200)
                self.send_header('Content-Type', 'video/mp2t' if stalled_body else 'video/mp4')
                if not stalled_body:
                    self.send_header('Accept-Ranges', 'bytes')
                    self.send_header('Content-Length', str(len(data) - start))
                if start:
                    self.send_header('Content-Range', f'bytes {start}-{len(data)-1}/{len(data)}')
                self.end_headers()
                try:
                    body = data[start:len(data)*3//4] if packet_stall else data[start:]
                    self.wfile.write(body); self.wfile.flush()
                    if stalled_body or packet_stall:
                        done.wait(15)
                except (BrokenPipeError, ConnectionResetError):
                    pass

        server = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        server.daemon_threads = True
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        base = f'http://127.0.0.1:{server.server_port}'
        env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
        try:
            for index, probe in enumerate(probes):
                for mode, route in [('v', 'open'), ('a', 'open'), ('c', 'subtitle'),
                                    ('s', 'recover'), ('t', 'recover'), ('r', 'read'),
                                    ('u', 'packet-recover'), ('g', 'packet-recover')]:
                    endpoint = f'/{route}-{index}-{mode}'
                    output = run([probe, mode, base + endpoint], env=env)
                    assert 'responsive worker passed' in output, output
                    assert requests[endpoint] >= (2 if route.endswith('recover') else 1), requests
                    print('PASS', probe.name, mode, 'stalled operation cancelled/recovered')

            many = root / 'many.srt'
            many.write_text(''.join(f'{i+1}\n00:00:01,000 --> 00:00:02,000\nCaption {i}\n\n' for i in range(30000)))
            cases = [(1, ['--video-only', base + '/open-player']),
                     (2, ['--video-only', '--sub-file', base + '/subtitle-player', clip]),
                     (3, ['--video-only', '--sub-file', many, clip]),
                     (0, [base + '/audio-start-player']),
                     (4, ['--video-only', base + '/delayed-player'])]
            for stage, options in cases:
                before = time.monotonic()
                output = run([player, *options], env=dict(env, BULGAWATCH_TEST_RESPONSIVE=str(stage)))
                row = next(line for line in output.splitlines() if line.startswith('responsive-window '))
                fields = dict(part.split('=') for part in row.split()[1:])
                assert float(fields['gap_ms']) < 1000 and float(fields['quit_ms']) < 2000, row
                assert time.monotonic() - before < 10, output
                if stage < 4:
                    assert int(fields['stage']) == (4 if stage == 0 else stage), row
                print('PASS player startup stage', stage, row)
            assert requests['/audio-start-player'] >= 2, requests
        finally:
            done.set(); server.shutdown(); server.server_close(); thread.join(timeout=2)


if __name__ == '__main__':
    main()
