#!/usr/bin/env python3
"""Saved defaults, command-line precedence and language preferences in the real player."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ffmpeg', required=True)
    parser.add_argument('--player', required=True)
    args = parser.parse_args()
    env = {k: v for k, v in os.environ.items() if not k.startswith('BULGAWATCH_')}
    with tempfile.TemporaryDirectory(prefix='bulgawatch-config-') as directory:
        root = Path(directory)
        state = root / 'state'
        state.mkdir()
        config = state / 'config.txt'
        env.update(BULGAWATCH_STATE_DIR=str(state), BULGAWATCH_TEST_RESUME='')

        def run(*options, expected=0):
            result = subprocess.run([str(v) for v in (args.player, *options)], capture_output=True, text=True,
                                    timeout=30, env=env)
            assert result.returncode == expected, (options, result.returncode, result.stdout, result.stderr)
            return result

        captions, clip, song = root / 'captions.srt', root / 'clip.mkv', root / 'song.wav'
        captions.write_text('1\n00:00:00,000 --> 00:00:04,000\nHello\n')
        inputs = ['-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=4',
                  '-f', 'lavfi', '-i', 'sine=sample_rate=48000:duration=4', '-i', captions]
        languages = ['-metadata:s:a:0', 'language=eng', '-metadata:s:a:1', 'language=jpn',
                     '-metadata:s:s:0', 'language=eng', '-metadata:s:s:1', 'language=eng', '-metadata:s:s:2', 'language=ger',
                     '-disposition:s:0', 'forced', '-disposition:s:1', '0', '-disposition:s:2', '0']
        for output, extra in ((clip, ['-c:s', 'srt']), (root / 'clip.mp4', ['-c:s', 'mov_text'])):
            subprocess.run([args.ffmpeg, '-v', 'error', *inputs, '-map', '0', '-map', '1', '-map', '1', '-map', '2',
                            '-map', '2', '-map', '2', '-c:v', 'libx264', '-g', '24', '-c:a', 'aac', *extra,
                            *languages, output], check=True)
        subprocess.run([args.ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'sine=duration=0.3', song], check=True)

        def warnings(result):
            return [line for line in result.stdout.splitlines() if line.startswith('Configuration line')]

        def audio(result):
            row = next(row for row in result.stderr.splitlines() if 'kind=final section=audio' in row)
            return dict(part.split('=', 1) for part in row.split() if '=' in part)

        assert 'scaler bilinear' in run(clip).stdout
        config.write_text('# Mine\r\n\n  scale=lanczos3  \nspeed = 1.5\ndither = none\nresume = no\nvolume = 40\n')
        result = run(clip)
        assert 'scaler lanczos3' in result.stdout and 'speed=1.500000' in result.stdout, result.stdout
        assert 'dither none' in result.stdout and not warnings(result), result.stdout
        result = run('--scale', 'bilinear', '--speed', '1', clip)
        assert 'scaler bilinear' in result.stdout and 'speed=1.000000' in result.stdout and 'dither none' in result.stdout
        assert 'scaler bilinear' in run('--config', 'no', clip).stdout
        other = root / 'other.txt'
        other.write_text('scale = ewa-lanczossharp')
        assert 'scaler ewa' in run('--config', other, clip).stdout
        run('--config', root / 'missing.txt', clip, expected=2)
        run('--config', 'no', '--config', 'no', clip, expected=2)
        config.write_text('scale = lanczos3\nosd = no\nresume = no\nvolume = 40\naudio-lang = ja\nsub-lang = en\ngpu-frames = 1\n')
        for options in (['--audio-only', song], [song], ['--probe', clip], ['--list-tracks', clip], ['--video-only', clip], ['--help']):
            assert not warnings(run(*options)), options
        print('PASS defaults, precedence, alternatives and modes')

        config.write_text('hdr-peak = 1000\nhdr = tone-map\noutput-depth = 16\n')
        assert not warnings(run(clip))
        for options in (['--hdr', 'reject'], ['--hdr-adaptive', 'yes'], ['--dither', 'ordered'], ['--hdr', 'native']):
            assert not warnings(run(*options, clip)), options
        config.write_text('hdr-peak = 1000\nscale = lanczos3')
        result = run(clip)
        assert 'scaler lanczos3' in result.stdout
        if sys.platform == 'linux':
            assert not warnings(result), result.stdout
        else:
            assert len(warnings(result)) == 1 and 'line 1' in warnings(result)[0]
        config.write_text('scale\nscale = huge\nsid = 3\nnonsense = 1\nvolume = 101\nscale = lanczos3\nscale = bilinear\naudio-lang = e\n')
        result = run(clip)
        assert [int(line.split()[2].rstrip(':')) for line in warnings(result)] == [1, 2, 3, 4, 5, 7, 8], result.stdout
        assert 'scaler lanczos3' in result.stdout
        print('PASS dependent settings and mistakes')

        config.unlink()
        for engine in ('provider', 'native'):
            for source in (clip, root / 'clip.mp4'):
                base = ['--stats', '--media-engine', engine, source]
                assert audio(run(*base))['stream'] == '1'
                for value, stream in (('ja', '2'), ('jpn,en', '2'), ('en-US,ja', '1'), ('fr', '1'), ('fr,JA', '2')):
                    assert audio(run('--audio-lang', value, *base))['stream'] == stream, (engine, source, value)
                assert audio(run('--audio-lang', 'ja', '--aid', '1', *base))['stream'] == '1'
        for source in (clip, root / 'clip.mp4'):
            for value, loaded in (('en', True), ('de', True), ('fr', False), ('no', False)):
                assert ('initial subtitle delay' in run('--sub-lang', value, source).stdout) == loaded, (source, value)
            assert 'initial subtitle delay' not in run('--sub-lang', 'en', '--sid', 'no', source).stdout
        for options in (['--volume', '101'], ['--volume', 'x'], ['--audio-lang', ''], ['--sub-lang', 'e'], ['--sub-lang', 'en,'],
                        ['--audio-only', '--sub-lang', 'en'], ['--probe', '--volume', '5'], ['--video-only', '--audio-lang', 'en']):
            run(*options, clip, expected=2)
        print('PASS languages')

        long = root / 'long.mkv'
        subprocess.run([args.ffmpeg, '-v', 'error', '-stream_loop', '89', '-i', clip, '-map', '0', '-c', 'copy', long], check=True)
        config.write_text('sub-lang = de,en\n')

        def chosen(*options, actions='f' * 14):
            env['BULGAWATCH_TEST_RESUME'] = actions
            run(*options, long)
            text = next((state / 'resume').iterdir()).read_text()
            return int(text.split('\nsubtitle ')[1].split()[0])

        assert chosen('--sub-lang', 'en') == 4
        assert chosen(actions='') == 4
        assert chosen('--sid', 'no', actions='') == -2 and chosen(actions='') == -2
        assert chosen('--sub-lang', 'fr', '--sid', '5', actions='') == 5
        print('PASS preferences and resumed sessions')


if __name__ == '__main__':
    main()
