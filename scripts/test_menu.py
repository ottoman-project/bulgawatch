#!/usr/bin/env python3
"""Menu bar choices and reports with the real player loop and a fake window."""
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
    with tempfile.TemporaryDirectory(prefix='bulgawatch-menu-') as directory:
        root = Path(directory)
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=60,
                                    env=dict(env, **extra))
            assert result.returncode == 0, (command, result.returncode, result.stdout[-2500:], result.stderr[-1500:])
            return result.stdout

        captions = root / 'captions.srt'
        captions.write_text('1\n00:00:00,000 --> 00:10:00,000\nHello\n')
        first, second = root / 'Show 1.mkv', root / 'Show 2.mkv'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=20',
             '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=20', '-i', captions,
             '-map', '0', '-map', '1', '-map', '1', '-map', '2', '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '24',
             '-c:a', 'aac', '-c:s', 'srt', '-metadata:s:a:0', 'language=eng', '-metadata:s:a:1', 'language=ger', first])
        second.write_bytes(first.read_bytes())

        def play(actions, *options):
            out = run([args.player, '--config', 'no', '--resume', 'no', *options], BULGAWATCH_TEST_RESUME=actions)
            menus = [dict(part.split('=') for part in row.split()[1:]) for row in out.splitlines()
                     if row.startswith('menu ready=')]
            return menus, out

        def reports():
            menus, out = play('wwmwpwvwPwdw', '--sid', '3', first)
            assert menus[0]['ready'] == '0' and menus[0]['tracks'] == '0', menus[0]
            ready = [menu for menu in menus if menu['ready'] == '1']
            settled = [menu for menu in ready if menu['tracks'] == '2']
            start = settled[0]
            assert (start['paused'], start['previous'], start['next'], start['pitch'], start['subtitles'],
                    start['visible']) == ('0', '0', '1', '1', '1', '1'), start
            assert re.findall(r'menu track (\d) stream=(\d)', out) == [('0', '1'), ('1', '2')], out
            last = menus[-1]
            assert (last['paused'], last['visible']) == ('0', '0'), last
            assert any(menu['paused'] == '1' for menu in settled), menus
            assert len(menus) < 20, menus

        def choices():
            menus, _ = play('ww2wAw', first)
            last = menus[-1]
            assert (last['speed'], last['stream']) == ('2.00', '2'), menus
            menus, _ = play('wwAwAwnw', first)
            last = menus[-1]
            assert (last['stream'], last['previous'], last['next']) == ('2', '1', '0'), menus

        def open_menu():
            _, out = play('wwMMw', '--auto-next', 'no', first)
            counts = [int(v) for v in re.findall(r'menu open presents=(\d+)', out)]
            assert len(counts) == 2 and all(18 <= count <= 28 for count in counts), counts
            _, out = play('wwpwMw', '--auto-next', 'no', first)
            assert re.findall(r'menu open presents=(\d+)', out) == ['0'], out
            short = root / 'short 1.mkv'
            run([args.ffmpeg, '-v', 'error', '-i', first, '-t', '1.5', '-map', '0:v', '-c', 'copy', short])
            (root / 'short 2.mkv').write_bytes(second.read_bytes())
            menus, out = play('wwMww', short)
            assert menus[-1]['previous'] == '1', (menus, out)

        with ThreadPoolExecutor(3) as pool:
            for job in [pool.submit(job) for job in (reports, choices, open_menu)]:
                job.result()
        print('PASS menu bar')


if __name__ == '__main__':
    main()
