#!/usr/bin/env python3
"""Media commands and Now Playing reports with the real player loop and a fake window."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-media-') as directory:
        root = Path(directory)
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=60,
                                    env=dict(env, **extra))
            assert result.returncode == 0, (command, result.returncode, result.stdout[-1500:], result.stderr[-1500:])
            return result.stdout

        first, second = root / 'Show E1 é.mkv', root / 'Show E2.name.mkv'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=8:duration=30',
             '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '8', first])
        second.write_bytes(first.read_bytes())

        def play(actions, *options):
            out = run([args.player, '--video-only', '--config', 'no', '--resume', 'no', *options],
                      BULGAWATCH_TEST_RESUME=actions)
            states = [(float(p), float(r), int(on)) for p, r, on in
                      re.findall(r'media state position=(\S+) rate=(\S+) playing=(\d)', out)]
            settled = [state for state in states if state[1] or not state[2]]
            assert re.findall(r'window name=(.*)', out) == re.findall(r'media video title=(.*) duration=', out), out
            return re.findall(r'media video (.*)', out), settled, states

        def commands():
            videos, states, every = play('wwHHwPPww', '--auto-next', 'no', first)
            assert videos == ['title=Show E1 é duration=30.0 previous=0 next=0'], videos
            assert [state[1:] for state in states] == [(1, 1), (0, 0), (1, 1)] and len(every) < 8, every
            assert abs(states[1][0] - states[2][0]) < 0.3, states

        def toggles():
            _, states, _ = play('wwpwpw', '--auto-next', 'no', '--speed', '1.5', first)
            assert [state[1:] for state in states] == [(1.5, 1), (0, 0), (1.5, 1)], states

        def seeks():
            _, states, _ = play('wwTw', '--auto-next', 'no', first)
            assert 19 <= states[-1][0] <= 21 and states[-1][1:] == (1, 1), states
            _, states, _ = play('wpwTw', '--auto-next', 'no', first)
            assert 19 <= states[-1][0] <= 21 and states[-1][1:] == (0, 0), states

        def lists():
            videos, states, _ = play('wwwnw', first)
            assert videos == ['title=Show E1 é duration=30.0 previous=0 next=1',
                              'title=Show E2.name duration=30.0 previous=1 next=0'], videos
            assert states[-1][0] < 1, states

        with ThreadPoolExecutor(4) as pool:
            for job in [pool.submit(job) for job in (commands, toggles, seeks, lists)]:
                job.result()
        print('PASS media commands and Now Playing')


if __name__ == '__main__':
    main()
