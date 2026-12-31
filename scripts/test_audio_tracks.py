#!/usr/bin/env python3
"""Track selection/switching with real decoders, PCM identity and failure recovery."""
import argparse
import array
import math
import os
from pathlib import Path
import shutil
import select
import subprocess
import tempfile


def run(command, **kwargs):
    r = subprocess.run(list(map(str, command)), capture_output=True, timeout=25, **kwargs)
    assert r.returncode == 0, (command, r.returncode, r.stdout[-1500:], r.stderr[-2500:])
    return r


def fixture(ffmpeg, root):
    clip = root/'tracks.mkv'
    run([ffmpeg, '-v', 'error', '-f', 'lavfi', '-i', 'testsrc2=size=320x180:rate=24:duration=4',
         '-f', 'lavfi', '-i', 'sine=frequency=440:sample_rate=44100:duration=4',
         '-f', 'lavfi', '-i', 'aevalsrc=0.05*sin(2*PI*660*t)|0.04*sin(2*PI*880*t):s=48000:d=4',
         '-itsoffset', '0.15', '-f', 'lavfi', '-i', 'aevalsrc='+ '|'.join(['0.02*sin(2*PI*1100*t)']*6)+':s=32000:d=1.2:c=5.1',
         '-map', '0:v', '-map', '1:a', '-map', '2:a', '-map', '3:a', '-c:v', 'ffv1', '-c:a', 'pcm_s16le',
         '-metadata:s:a:0', 'language=eng', '-metadata:s:a:0', 'title=Original',
         '-metadata:s:a:1', 'language=bul', '-metadata:s:a:1', 'title=Дублаж',
         '-metadata:s:a:2', 'language=fra', '-metadata:s:a:2', 'title=Коментар {\\pos(1,1)}\\N\n'+('é🐻'*100),
         '-disposition:a:0', '0', '-disposition:a:1', 'default', '-disposition:a:2', '0', clip])
    return clip


def frequency(samples, rate):
    crossings = []
    for i in range(1, len(samples)):
        if samples[i-1] <= 0 < samples[i]:
            crossings.append(i-1-samples[i-1]/(samples[i]-samples[i-1]))
    assert len(crossings) > 10
    return (len(crossings)-1)*rate/(crossings[-1]-crossings[0])


def pcm_segments(pcm, trace, rate):
    data = array.array('f', pcm.read_bytes())
    assert data and all(math.isfinite(x) and abs(x)<1 for x in data)
    rows = [dict(p.split('=') for p in line.split()) for line in trace.read_text().splitlines()]
    offsets = [int(r['offset'])//4 for r in rows]+[len(data)]
    assert all(abs(float(r['gain'])-.35)<1e-5 for r in rows), rows
    for i, expected in enumerate(((440,440), (660,880), (1320,1760), (2200,2200))):
        segment = data[offsets[i]:offsets[i+1]]
        assert len(segment) >= 4800
        for c, hz in enumerate(expected):
            actual = frequency(segment[c::2][512:10000], rate)
            assert abs(actual-hz)<3, (i,c,actual,hz)
    print('PASS PCM identifies each selected track, downmix and preserved pitch-shifting speed')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--ffmpeg',required=True); p.add_argument('--probe',action='append',required=True); p.add_argument('--player',required=True)
    args=p.parse_args(); base={k:v for k,v in os.environ.items() if not k.startswith('BULGAWATCH_TEST_')}
    with tempfile.TemporaryDirectory(prefix='bulga-tracks-') as directory:
        root=Path(directory); clip=fixture(args.ffmpeg,root)
        listing=run([args.player,'--list-tracks',clip],env=base).stdout.decode()
        assert all(f'[{i}] audio' in listing for i in (1,2,3)) and listing.count('selectable with --aid')==3
        assert '44100' not in listing or 'eng' in listing
        for binary in args.probe:
            for rate in (48000,44100):
                pcm=root/'capture.f32'; trace=root/'trace.txt'
                env=dict(base,BULGAWATCH_TEST_PCM=str(pcm),BULGAWATCH_TEST_TRACK_TRACE=str(trace),BULGAWATCH_TEST_AUDIO_RATE=str(rate))
                output=run([binary,clip,'switch'],env=env).stdout.decode()
                assert 'Дублаж' in output and 'Коментар' in output and '\\pos' not in output and '{' not in output
                pcm_segments(pcm,trace,rate)
                print(Path(binary).name, rate, output.splitlines()[-1])
            changing=root/'changing.mkv'; replacement=root/'replacement.mkv'; shutil.copyfile(clip,changing)
            run([args.ffmpeg,'-v','error','-y','-i',clip,'-map','0:v','-map','0:1','-c','copy',replacement])
            process=subprocess.Popen([binary,str(changing),'restore'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=base,bufsize=0)
            seen=[]
            try:
                while True:
                    assert select.select([process.stdout],[],[],10)[0], "replacement handshake timed out"
                    line=process.stdout.readline(); seen.append(line)
                    assert line, (process.poll(),b''.join(seen),process.stderr.read())
                    if b'READY_FOR_REPLACEMENT' in line: break
                os.replace(replacement,changing)
                output,error=process.communicate(input=b'x',timeout=10)
                assert process.returncode==0 and b'PASS failed switch' in output,(process.returncode,output,error)
            finally:
                if process.poll() is None: process.kill(); process.wait()
            print('PASS',Path(binary).name,'failed-open rollback')
        mp4=root/'tracks.mp4'
        run([args.ffmpeg,'-v','error','-i',clip,'-map','0:v','-map','0:a','-c:v','mpeg4','-c:a','aac','-b:a','192k',mp4])
        pcm=root/'aac.f32'; trace=root/'aac.txt'
        r=run([args.probe[-1],mp4,'switch'],env=dict(base,BULGAWATCH_TEST_PCM=str(pcm),BULGAWATCH_TEST_TRACK_TRACE=str(trace)))
        pcm_segments(pcm,trace,48000)
        print('PASS MP4/AAC switching across distinct stream time bases and codec priming')
        for values in (['--aid'],['--aid','-1'],['--aid','1.5'],['--aid','2147483648'],['--aid','no'],
                       ['--aid','1','--aid','2'],['--aid','1','--video-only'],['--aid','1','--probe'],['--aid','auto','--list-tracks']):
            r=subprocess.run([args.player,*values,str(clip)],capture_output=True,timeout=5,env=base)
            assert r.returncode==2,(values,r.returncode,r.stdout,r.stderr)
        for index in ('0','99'):
            r=subprocess.run([args.player,'--audio-only','--aid',index,str(clip)],capture_output=True,timeout=5,env=base)
            assert r.returncode==1,(index,r.returncode,r.stdout,r.stderr)
        pcm=root/'selected.f32'
        r=run([args.player,'--audio-only','--aid','2','--stats',clip],env=dict(base,BULGAWATCH_TEST_PCM=str(pcm)))
        assert b'stream=2 ' in r.stderr and b'track_error=0' in r.stderr
        ref=run([args.ffmpeg,'-v','error','-i',clip,'-map','0:2','-af','aformat=sample_fmts=flt:sample_rates=48000:channel_layouts=stereo','-f','f32le','-']).stdout
        actual=array.array('f',pcm.read_bytes()); expected=array.array('f',ref)
        assert len(actual)==len(expected),(len(actual),len(expected))
        assert max(abs(a-b) for a,b in zip(actual,expected))<1e-4
        print('PASS --aid CLI, invalid indices/types, metadata and explicit selected-stream PCM oracle')


if __name__=='__main__': main()
