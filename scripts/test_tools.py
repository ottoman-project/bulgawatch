#!/usr/bin/env python3
"""Stepping, jumps, repeating, subtitle style, sound delay, screenshots and recent files with the real player loop and a fake window."""
import argparse
from array import array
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
    parser.add_argument('--engine', action='append')
    args = parser.parse_args()
    args.player = Path(args.player).resolve()
    engines = args.engine or ['auto', 'native']
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-tools-') as directory:
        root = Path(directory).resolve()
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, expected=0, cwd=None, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=25, cwd=cwd,
                                    env=dict(env, **extra))
            assert result.returncode == expected, (command, result.returncode, result.stdout[-2500:], result.stderr[-900:])
            return result.stdout

        captions = root / 'captions.srt'
        captions.write_text('1\n00:00:00,000 --> 00:10:00,000\nHello\n')
        clip, uneven = root / 'clip.mkv', root / 'uneven.mkv'
        make = [args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=360',
                '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=360']
        coding = ['-c:v', 'libx264', '-preset', 'ultrafast', '-g', '48', '-bf', '2', '-c:a', 'aac']
        run([*make, *coding, clip])
        run([*make, '-t', '20', '-vf', "select='not(mod(n,7))+not(mod(n,5))'", '-fps_mode', 'vfr', *coding, uneven])

        def play(actions, *options, resume='no', file=clip):
            out = run([args.player, '--config', 'no', '--resume', resume, *options, file], BULGAWATCH_TEST_RESUME=actions)
            return [(int(ink), float(pts), int(top)) for ink, pts, top in
                    re.findall(r'overlay ink=(\d+) presents=\d+ pts=(-?[\d.]+) top=(-?\d+)', out)], out

        def times(actions, *options, **extra):
            return [pts for _, pts, _ in play(actions, *options, **extra)[0]]

        def steps():
            for engine in engines:
                got = times('wwpwo.o.o.o,wo,wo,wo.opwo', '--media-engine', engine)
                frames = [round((v - got[0]) * 24, 1) for v in got[:-1]]
                assert frames == [0, 1, 2, 3, 2, 1, 0, 1], (engine, frames)
                assert 0.7 < got[-1] - got[-2] < 1.6, got
            got = times('.wo,wo,wo,wo,wo,wo,wo')
            assert got == sorted(got, reverse=True) and got[-1] == 0, got
            for engine in engines:
                got = times('wwpwo.wo.wo.wo.wo,wo,wo,wo,wo', '--media-engine', engine, file=uneven)
                assert got[:5] == got[:3:-1] and len(set(got)) == 5, (engine, got)
            got = times('wwpw......wo2wo')
            assert got[0] == got[1], got

        def jumps():
            start, there, back = times('wo>o<o')
            assert 29.5 < there - start < 31.5 and 29 < there - back < 31.5, (start, there, back)

        def repeats():
            got = times('wwLwwLwowowowo')
            assert max(got) - min(got) < 2.2, got
            got = times('wwLwwLwwwLwwwo')
            assert got[0] > 4, got
            _, out = play('w>Lw<LwLw')
            assert [int(v) for v in re.findall(r' loop=(\d)', out)][-1] == 0 and ' loop=2' in out, out

        def style():
            (normal, larger, smaller, raised, reset), _ = play('wpo++wo----woUUUUwo0wo', '--sub-file', captions)
            assert smaller[0] < normal[0] < larger[0] and reset == normal, (normal, larger, smaller, reset)
            assert raised[2] < smaller[2] - 40, (smaller, raised)
            (styled,), _ = play('wo', '--sub-file', captions, '--sub-scale', '1.2', '--sub-position', '20')
            assert abs(styled[0] - larger[0]) < 40 and styled[2] < larger[2] - 40, (styled, larger)
            for options in (['--sub-scale', '4'], ['--sub-position', '95'], ['--sub-scale', 'big'],
                            ['--audio-delay', '11'], ['--audio-delay', '1', '--audio-delay', '1'],
                            ['--probe', '--audio-delay', '1'], ['--audio-only', '--sub-scale', '1']):
                run([args.player, *options, clip], 2)

        def sound():
            tone = root / 'tone.wav'
            run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'aevalsrc=0.2+0.1*sin(t*t*900):s=48000:d=3', '-ac', '1', tone])

            def pcm(*options):
                file = root / f"pcm{'_'.join(options)}"
                run([args.player, '--config', 'no', '--audio-only', *options, tone], BULGAWATCH_TEST_PCM=str(file))
                return array('f', file.read_bytes())[::2]
            plain, late, early = pcm(), pcm('--audio-delay', '0.5'), pcm('--audio-delay', '-0.5')
            half = 24000
            assert max(map(abs, late[:half - 50])) == 0 and len(late) - len(plain) == half, (len(plain), len(late))
            assert len(plain) - len(early) == half, (len(plain), len(early))
            for a, b in ((plain[1000:90000], late[half + 1000:half + 90000]), (plain[half + 1000:90000], early[1000:90000 - half])):
                assert max(abs(x - y) for x, y in zip(a, b)) < 1e-3
            got = times('w>>>wXXXZwo', resume='yes')
            assert 90 < got[0] < 95, got
            entry, = (root / 'state' / 'resume').iterdir()
            assert 'audio-delay-ms 100\n' in entry.read_text()
            play('wwR', resume='yes')
            assert 'audio-delay-ms 0\n' in entry.read_text()

        def screenshots():
            file = root / 'A clip.mkv'
            os.link(clip, file)
            _, out = play('wwpCwcwo', '--sub-file', captions, '--screenshot-folder', root / 'shots', file=file)
            shots = re.findall(r'screenshot (\d+x\d+) ink=(\d+) folder=(.*) name=(.*)', out)
            assert [shot[0] for shot in shots] == ['320x180'] * 2 and int(shots[0][1]) > 0 and shots[1][1] == '0', shots
            assert shots[0][2:] == (str(root / 'shots'), 'A clip 00-01'), shots
            assert int(re.findall(r'overlay ink=(\d+)', out)[-1]) > 2 * int(shots[0][1]), out
            _, out = play('wC', file=file)
            assert re.findall(r' folder=(.*) name', out) == [str(Path.home() / 'Pictures/BulgaWatch')], out

        def recents():
            state = root / 'recent-state'
            files = [root / f'recent {n}.mkv' for n in range(12)]
            for file in files:
                os.link(clip, file)

            def visit(actions, file, *options, resume='yes'):
                out = run([args.player, '--config', 'no', '--resume', resume, *options, file], cwd=root,
                          BULGAWATCH_TEST_RESUME=actions, BULGAWATCH_STATE_DIR=str(state))
                shown = re.findall(r'recent (\d+) percent=(\d+) path=(.*)', out)
                if resume == 'no':
                    assert not shown, shown
                    return []
                last = len(shown) - 1 - [row[2] for row in shown[::-1]].index('')
                return [(Path(path).name, int(percent)) for _, percent, path in shown[last + 1:]]
            visit('', files[0], resume='no')
            assert not state.exists()
            for file in files:
                shown = visit('w', file, '--auto-next', 'no')
            assert [name for name, _ in shown] == [file.name for file in files[:1:-1]], shown
            assert visit('w>>>>w', files[5].name, '--auto-next', 'no')[:2] == [(files[5].name, 33), (files[11].name, 0)]
            saved = state / 'recent'
            rows = saved.read_text().splitlines()
            assert len(rows) == 10 and rows[0].endswith(f' 360 {root / files[5].name}'), rows
            assert saved.stat().st_mode & 0o777 == 0o600 and {file.name for file in state.iterdir()} <= {'recent', 'resume'}
            saved.write_text('broken\n5 10 relative\n5 10 /there.mkv\n')
            shown = visit('w', files[1], '--auto-next', 'no')
            assert shown == [(files[1].name, 33), ('there.mkv', 50)], shown
            assert visit('w!w', files[1], '--auto-next', 'no') == [] and not saved.exists()

        with ThreadPoolExecutor(3) as pool:
            for job in [pool.submit(job) for job in (steps, jumps, repeats, style, sound, screenshots, recents)]:
                job.result()
        print('PASS stepping, jumps, repeating, subtitle style, sound delay, screenshots and recent files')


if __name__ == '__main__':
    main()
