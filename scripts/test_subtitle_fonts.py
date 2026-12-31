#!/usr/bin/env python3
"""Subtitles use the fonts attached to a video."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
import tempfile

SOURCE = Path('/System/Library/Fonts/Supplemental/Courier New.ttf')
REAL, FAKE = 'Courier New', 'Bulga Fontz'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    if not SOURCE.exists():
        print('SKIP', SOURCE, 'is not installed')
        return
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-fonts-') as directory:
        root = Path(directory)
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=60,
                                    env=dict(env, **extra))
            assert result.returncode == 0, (command, result.returncode, result.stdout[-1500:], result.stderr[-1500:])
            return result

        data = SOURCE.read_bytes()
        for encoding in ('utf-16-be', 'ascii'):
            data = data.replace(REAL.encode(encoding), FAKE.encode(encoding))
        font, damaged = root / 'font.ttf', root / 'damaged.ttf'
        font.write_bytes(data)
        damaged.write_bytes(data[:2000])

        def script(name, family):
            file = root / name
            file.write_text(f'''[Script Info]
ScriptType: v4.00+
PlayResX: 320
PlayResY: 180

[V4+ Styles]
Format: Name, Fontname, Fontsize, PrimaryColour, OutlineColour, BorderStyle, Outline, Shadow, Alignment, Encoding
Style: Default,{family},24,&H00FFFFFF,&H00000000,1,0,0,2,1

[Events]
Format: Layer, Start, End, Style, Text
Dialogue: 0,0:00:00.00,0:10:00.00,Default,Illicit quiz
''')
            return file
        original, embedded = script('original.ass', REAL), script('embedded.ass', FAKE)
        clip = root / 'clip.mkv'
        run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=8:duration=20',
             '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '8', clip])

        def video(name, subtitles, *fonts, mime='application/x-truetype-font'):
            file = root / name
            command = [args.ffmpeg, '-v', 'error', '-i', clip, '-i', subtitles, '-map', '0', '-map', '1', '-c', 'copy']
            for i, value in enumerate(fonts):
                command += ['-attach', value, f'-metadata:s:t:{i}', f'mimetype={mime}']
            run([*command, file])
            return file

        def ink(actions, *options):
            result = run([args.player, '--video-only', '--config', 'no', '--resume', 'no', *options],
                         BULGAWATCH_TEST_RESUME=actions)
            return [int(v) for v in re.findall(r'overlay ink=(\d+)', result.stdout)], result.stderr

        cases = {
            'installed': (video('installed.mkv', original), 'wo'),
            'missing': (video('missing.mkv', embedded), 'wo'),
            'attached': (video('attached.mkv', embedded, font), 'wo'),
            'plain data': (video('plain.mkv', embedded, font, mime='application/octet-stream'), 'wo'),
            'damaged first': (video('damaged.mkv', embedded, damaged, font), 'wo'),
            'only damaged': (video('broken.mkv', embedded, damaged), 'wo'),
        }
        with ThreadPoolExecutor(4) as pool:
            jobs = {name: pool.submit(ink, actions, '--sid', '1', file) for name, (file, actions) in cases.items()}
            jobs['switched'] = pool.submit(ink, 'swo', cases['attached'][0])
            jobs['followed'] = pool.submit(ink, 'wnwo', '--sid', '1', cases['missing'][0], cases['attached'][0])
            shown = {name: job.result() for name, job in jobs.items()}
        values = {name: result[0] for name, result in shown.items()}
        real, fallback = values['installed'], values['missing']
        assert len(real) == 1 and real[0] > 0 and fallback[0] > 0 and real != fallback, values
        for name in ('attached', 'plain data', 'damaged first', 'switched', 'followed'):
            assert values[name] == real, (name, values, shown[name][1][-1500:])
        assert values['only damaged'] == fallback, values
        print('PASS attached fonts', values)


if __name__ == '__main__':
    main()
