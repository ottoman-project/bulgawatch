#!/usr/bin/env python3
"""Several files, folders and following episodes with the real player loop and a fake window."""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    parser.add_argument('--probe', action='append', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-playlist-') as directory:
        root = Path(directory)
        env['BULGAWATCH_STATE_DIR'] = str(root / 'state')

        def run(command, expected=0, cwd=None, **extra):
            result = subprocess.run([str(v) for v in command], capture_output=True, text=True, timeout=60,
                                    cwd=cwd, env=dict(env, **extra))
            assert result.returncode == expected, (command, result.returncode, result.stdout[-1500:], result.stderr[-800:])
            return result

        def ffmpeg(*options):
            run([args.ffmpeg, '-v', 'error', '-y', *options])

        def play(actions, *options, expected=0, cwd=None, resume='no', opened=()):
            result = run([args.player, '--config', 'no', '--stats', '--resume', resume, *options], expected, cwd,
                         BULGAWATCH_TEST_RESUME=actions,
                         BULGAWATCH_TEST_OPEN=';'.join('|'.join(map(str, group)) for group in opened))
            seen = [names.get(int(v), int(v)) for v in re.findall(r'overlay ink=(\d+)', result.stdout)]
            finals = [row for row in result.stderr.splitlines() if 'kind=final ' in row and 'section=sync' in row]
            return seen, len(finals), result

        for probe in args.probe:
            assert 'playlist names passed' in run([probe]).stdout
        print('PASS names')

        def caption(name, text):
            file = root / name
            file.write_text(f'1\n00:00:00,000 --> 00:10:00,000\n{text}\n')
            return file
        texts = {'one': 'I', 'two': 'WW', 'three': 'WWWW', 'four': 'WWWWWWW', 'other': 'WWWWWWWWWWW'}
        captions = {name: caption(name + '.srt', text) for name, text in texts.items()}
        source = root / 'source.mkv'
        ffmpeg('-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=8:duration=30', '-f', 'lavfi', '-i',
               'sine=sample_rate=48000:duration=30', '-c:v', 'libx264', '-preset', 'ultrafast', '-g', '8',
               '-c:a', 'aac', source)

        def video(path, name, seconds=30):
            path.parent.mkdir(exist_ok=True)
            ffmpeg('-i', source, '-t', str(seconds), '-c', 'copy', path)
            shutil.copy(captions[name], path.with_suffix('.srt'))
            return path
        names = {0: None}
        show = root / 'show'
        episodes = [video(show / f'Show E{number}.mkv', name) for number, name in ((8, 'one'), (9, 'two'), (10, 'three'))]
        video(show / 'Another film.mkv', 'four')
        for episode, name in zip(episodes, texts):
            (ink,), _, _ = play('wo', '--auto-next', 'no', episode)
            assert ink and ink not in names, (ink, names)
            names[ink] = name
        (ink,), _, _ = play('wo', '--auto-next', 'no', show / 'Another film.mkv')
        names[ink] = 'four'
        (ink,), _, _ = play('wo', '--auto-next', 'no', '--sub-file', captions['other'], episodes[0])
        names[ink] = 'other'
        assert len(names) == 6, names

        def opening():
            film, extra = show / 'Another film.mkv', captions['other']
            assert play('woOwoOwonwoOwonwo', episodes[0], opened=[[film], [show], [episodes[1]]])[:2] == (
                ['one', 'four', 'four', 'one', 'two', 'three'], 6)
            assert play('wOwonwo', film, opened=[[episodes[2], episodes[0]]])[:2] == (['three', 'one'], 3)
            assert play('woOwo', '--sub-file', extra, episodes[0], opened=[[film]])[0] == ['other', 'four']

        def dropped_subtitles():
            film, extra = show / 'Another film.mkv', captions['other']
            assert play('woOwo', episodes[0], opened=[[extra]])[:2] == (['one', 'other'], 1)
            assert play('wvoOwo', episodes[0], opened=[[extra]])[:2] == ([None, 'other'], 1)
            assert play('wOwoswo', episodes[0], opened=[[extra]])[:2] == (['other', 'one'], 1)
            assert play('woOwo', episodes[0], opened=[[film, extra]])[:2] == (['one', 'other'], 2)

        def unusable():
            broken, nothing = root / 'broken.mkv', root / 'broken.srt'
            broken.write_bytes(b'not a video' * 100)
            nothing.write_text('')
            nothing_there = root / 'nothing'
            nothing_there.mkdir()
            assert play('woOwo', episodes[0], opened=[[nothing]])[:2] == (['one', 'one'], 1)
            assert play('woOwo', episodes[0], opened=[[nothing_there]])[:2] == (['one', 'one'], 1)
            assert play('wonwoOwoNwo', episodes[0], opened=[[broken]], expected=1)[0] == ['one', 'two', 'two', 'one']
            assert play('woOwo', episodes[0], opened=[[broken, episodes[1]]], expected=1)[0] == ['one', 'two']

        def keys():
            assert play('wonwonwonwo', episodes[0])[:2] == (['one', 'two', 'three', 'three'], 3)
            assert play('woNwoNwo', episodes[1])[:2] == (['two', 'one', 'one'], 2)
            assert play('nwo', '--auto-next', 'no', episodes[0])[:2] == (['one'], 1)
            assert play('nwo', episodes[0].name, cwd=show)[0] == ['two']
            assert play('nwo', '--video-only', episodes[0])[0] == ['two']
            print('PASS episode keys')

        def lists():
            assert play('onwonwonwonwo', show)[0] == ['four', 'one', 'two', 'three', 'three']
            assert play('wonwonwo', episodes[2], episodes[0])[0] == ['three', 'one', 'one']
            assert play('wonwoNwo', '--sub-file', captions['other'], *episodes[:2])[0] == ['other', 'two', 'other']
            empty = root / 'empty'
            empty.mkdir()
            assert 'No media files' in play('', empty, expected=1)[2].stdout
            for options in (['--probe', *episodes[:2]], ['--auto-next', 'maybe', episodes[0]],
                            ['--audio-only', '--auto-next', 'yes', episodes[0]]):
                run([args.player, '--config', 'no', *options], 2)
            print('PASS files and folders')

        def automatic():
            short = root / 'short'
            files = [video(short / f'Part {i + 1}.mkv', name, 4) for i, name in enumerate(('one', 'two', 'three'))]
            seen, count, result = play('wwwwwwwowwwwowwwwwo', files[0])
            assert (seen, count) == (['two', 'three', 'three'], 3), (seen, count, result)
            assert play('wwwwwwwo', '--auto-next', 'no', files[0])[:2] == (['one'], 1)
            assert play('wwpwwwwwo', files[0])[:2] == (['one'], 1)
            print('PASS automatic next')

        def broken():
            bad = root / 'bad'
            files = [video(bad / f'Part {i + 1}.mkv', name) for i, name in enumerate(('one', 'two', 'three'))]
            files[1].write_bytes(b'not a video' * 1000)
            assert play('wonwo', *files, expected=1)[0] == ['one', 'three']
            assert play('woNwo', files[2], expected=1)[0] == ['three', 'one']
            assert play('wo', files[1], expected=1)[0] == []
            files[0].write_bytes(b'not a video' * 1000)
            assert play('woNwo', files[2], expected=1)[0] == ['three', 'three']
            print('PASS broken files')

        def choices():
            folder = root / 'tracks'
            folder.mkdir()
            files = []
            for i, order in enumerate((('eng', 'ger'), ('ger', 'eng'), ('eng', 'ger'))):
                files.append(folder / f'Part {i + 1}.mkv')
                inputs = {'eng': captions['one'], 'ger': captions['two']}
                ffmpeg('-i', source, '-i', inputs[order[0]], '-i', inputs[order[1]], '-map', '0', '-map', '1', '-map', '2',
                       '-c:v', 'copy', '-c:a', 'copy', '-c:s', 'srt', '-metadata:s:s:0', f'language={order[0]}',
                       '-metadata:s:s:1', f'language={order[1]}', files[-1])
            assert play('wowswswonwonwo', files[0])[0] == [None, 'two', 'two', 'two']
            assert play('wonwo', '--sub-lang', 'de', files[0])[0] == ['two', 'two']
            assert play('wswswswonwo', '--sub-lang', 'de', files[0])[0] == ['two', 'two']
            assert play('wswonwo', '--sub-lang', 'de', files[0])[0] == [None, None]
            shutil.copy(captions['four'], folder / 'Part 1.srt')
            shutil.copy(captions['four'], folder / 'Part 2.srt')
            assert play('wowswonwo', files[0])[0] == ['four', None, None]
            assert play('wovwonwovwo', files[0])[0] == ['four', None, None, 'four']
            print('PASS choices last')

        def covers():
            folder = root / 'covers'
            folder.mkdir()
            tone = ['-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=2']
            art = {}
            for kind, color in (('jpg', 'red'), ('png', 'red'), ('blue', 'blue')):
                art[kind] = folder / f'art-{kind}.{"png" if kind == "blue" else kind}'
                ffmpeg('-f', 'lavfi', '-i', f'color={color}:s=60x40', '-frames:v', '1', art[kind])
            data = art['png'].read_bytes()
            block = struct.pack('>II', 3, 9) + b'image/png' + struct.pack('>IIIIII', 0, 60, 40, 24, 0, len(data)) + data
            picture = ['-metadata', 'METADATA_BLOCK_PICTURE=' + base64.b64encode(block).decode()]
            attached = ['-map', '0', '-map', '1', '-c:v', 'copy', '-disposition:v', 'attached_pic']
            made = {
                'three.mp3': [*tone, '-i', art['jpg'], *attached, '-id3v2_version', '3'],
                'four.mp3': [*tone, '-i', art['png'], *attached, '-id3v2_version', '4'],
                'song.m4a': [*tone, '-i', art['jpg'], *attached, '-c:a', 'aac'],
                'song.flac': [*tone, '-i', art['png'], *attached],
                'song.opus': [*tone, *picture], 'song.oga': [*tone, *picture, '-c:a', 'flac'],
                'song.mka': [*tone, '-attach', art['png'], '-metadata:s:t', 'mimetype=image/png', '-c:a', 'flac'],
            }
            for name, options in made.items():
                ffmpeg(*options, folder / name)
            def seen(name):
                result = play('w', folder / name)[2]
                assert result.stdout.count('cover ') == 1, result
                found = re.search(r'art 60x40 (\d+) (\d+) (\d+)', result.stdout)
                return tuple(map(int, found.groups())) if found else None
            def red(color):
                return color and color[0] > 240 and color[1] < 12 and color[2] < 12
            for name in made:
                assert red(seen(name)), (name, seen(name))
            plain = folder / 'plain.wav'
            ffmpeg(*tone, plain)
            assert seen('plain.wav') is None
            shutil.copy(art['blue'], folder / 'folder.png')
            assert red(seen('song.flac')) and seen('plain.wav')[2] > 240
            broken = (folder / 'song.flac').read_bytes().replace(b'IDAT', b'IDAX')
            (folder / 'broken.flac').write_bytes(broken)
            assert seen('broken.flac')[2] > 240
            print('PASS covers')

        def sounds():
            music = root / 'music'
            music.mkdir()
            for i in (1, 2):
                ffmpeg('-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=1', music / f'{i}.wav')
            assert run([args.player, '--config', 'no', '--audio-only', music]).stdout.count('Audio playback complete') == 2
            for options in ([music], [music / '1.wav', music / '2.wav']):
                _, played, result = play('www', *options)
                assert played == 2 and result.stdout.count('cover ') == 2, result
            for name, coding in (('song.m4a', ['-c:a', 'aac']), ('song.mp3', []), ('song.flac', []), ('song.mka', ['-c:a', 'aac'])):
                ffmpeg('-i', source, '-t', '20', '-vn', *coding, root / name)
                _, played, result = play('wwpwfwbwpww', root / name)
                assert played == 1 and result.stdout.count('cover ') == 1 and 'duration=20.' in result.stdout, result
                positions = [float(v) for v in re.findall(r'media state position=([\d.]+)', result.stdout)]
                assert max(positions) > 5.5 and positions[-1] < 3, positions
            covers()
            seen, played, result = play('wonwowwo', episodes[0], music / '1.wav', episodes[1])
            assert (seen, played) == (['one', None, 'two'], 3), (seen, result)
            print('PASS sound files')

        def pictures():
            folder = root / 'pictures'
            folder.mkdir()
            for name in ('Photo 1.png', 'Photo 2.jpg', 'Photo 10.png'):
                ffmpeg('-i', source, '-frames:v', '1', folder / name)
            def shown(result):
                return re.findall(r'window name=(.*)', result.stdout)
            everything = ['Photo 1', 'Photo 2', 'Photo 10']
            for options in ([folder], [folder / 'Photo 1.png'], ['--auto-next', 'no', folder / 'Photo 1.png'],
                            ['--media-engine', 'native', folder], ['--video-only', folder]):
                _, played, result = play('wwwnwnwNw', *options, resume='yes')
                assert shown(result) == everything + ['Photo 2'] and played == 4, (options, result)
                assert 'media state' not in result.stdout or not re.search(r'position=(?!0\.0)', result.stdout), result
            _, played, result = play('wpwHw,wLw2w', folder / 'Photo 2.jpg', resume='yes')
            assert played == 1 and 'paused=1' not in result.stdout and 'loop=1' not in result.stdout and 'speed=2' not in result.stdout, result
            saved = b''.join(p.read_bytes() for p in (root / 'state').rglob('*') if p.is_file())
            assert b'Photo' not in saved
            for name, kind in (('album', music_file), ('films', episodes[0])):
                mixed = root / name
                mixed.mkdir()
                shutil.copy(folder / 'Photo 2.jpg', mixed / 'cover.jpg')
                shutil.copy(kind, mixed / ('a' + kind.suffix))
                _, played, result = play('ww', mixed)
                assert played == 1 and shown(result) == ['a'] and 'next=1' not in result.stdout, result
            _, played, result = play('wwnwo', folder / 'Photo 1.png', episodes[0])
            assert played == 2, result
            assert run([args.player, '--config', 'no', '--probe', folder / 'Photo 2.jpg']).stdout == '1\n'
            listed = run([args.player, '--config', 'no', '--media-engine', 'native', '--list-tracks', folder / 'Photo 1.png'])
            assert 'codec=png' in listed.stdout
            broken = folder / 'Photo 3.png'
            broken.write_bytes((folder / 'Photo 1.png').read_bytes()[:500])
            _, played, result = play('wnw', folder / 'Photo 2.jpg', expected=1)
            assert shown(result)[-1] == 'Photo 10', result
            print('PASS pictures')

        music_file = root / 'a.wav'
        ffmpeg('-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=5', music_file)
        with ThreadPoolExecutor(4) as pool:
            jobs = [pool.submit(job) for job in (automatic, choices, broken, lists, keys, sounds, pictures,
                                                  opening, dropped_subtitles, unusable)]
            for job in jobs:
                job.result()


if __name__ == '__main__':
    main()
