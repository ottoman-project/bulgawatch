#!/usr/bin/env python3
"""Backend-free DSP checks: duration, pitch, alias rejection, stereo and packet invariance."""
import argparse
import array
import math
import random
from pathlib import Path
import subprocess


def signal(rate, seconds, frequency=443, stereo='same'):
    data = array.array('f')
    for i in range(round(rate * seconds)):
        x = .25 * math.sin(2 * math.pi * frequency * i / rate)
        data.extend((x, -x if stereo == 'anti' else 0 if stereo == 'silent' else x))
    return data


def process(binary, data, rate, speed, pitch, chunk=4096):
    result = subprocess.run([str(binary), str(rate), str(speed), str(chunk), pitch], input=data.tobytes(),
                            capture_output=True, timeout=30)
    assert result.returncode == 0, (binary, rate, speed, pitch, result.returncode, result.stderr[:1000])
    output = array.array('f', result.stdout)
    assert len(output) == math.floor(len(data) / 2 / speed + .5) * 2, (speed, pitch, len(data), len(output))
    assert all(math.isfinite(x) for x in output)
    return output


def rms(values):
    return math.sqrt(sum(x*x for x in values) / max(1, len(values)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary', action='append', required=True)
    args = parser.parse_args()
    for name in args.binary:
        binary = Path(name).resolve()
        tone = signal(48000, 1)
        for speed in (.1, .25, .5, 1, 1.25, 2, 4, 10):
            for pitch in ('yes', 'no'):
                actual = process(binary, tone, 48000, speed, pitch)
                n = len(actual)//2
                middle = actual[(n//5)*2:(n*4//5)*2:2]
                frequency = sum(a <= 0 < b for a,b in zip(middle, middle[1:])) * 48000 / len(middle)
                expected = 443 * (1 if pitch == 'yes' else speed)
                assert abs(frequency-expected) <= 2 * 48000 / len(middle), (speed,pitch,frequency,expected)
                assert .10 < rms(middle) < .20, (speed, pitch, 'amplitude', rms(middle))
                if speed == 1: assert actual == tone, '1x must be bit-exact'
        source = signal(48000, .7, stereo='anti')
        for speed in (.1, 1, 10):
            for pitch in ('yes','no'):
                a = process(binary, source, 48000, speed, pitch, 32768)
                b = process(binary, source, 48000, speed, pitch, 37)
                assert a == b, (speed, pitch, 'packet boundaries changed PCM')
                assert all(abs(a[i] + a[i+1]) < 1e-6 for i in range(0,len(a),2)), 'stereo phase changed'
        # Nonperiodic content and a partial final hop expose lost EOF search
        # history that a stationary sine or a hop-aligned duration can hide.
        rng = random.Random(1307)
        source = array.array('f', [rng.uniform(-.3, .3) for _ in range(48645 * 2)])
        for speed in (.1, 1.25, 10):
            a = process(binary, source, 48000, speed, 'yes', 32768)
            b = process(binary, source, 48000, speed, 'yes', 1)
            assert a == b, (speed, 'EOF search depends on input packets')
        for rate in (8000,44100,192000,384000):
            data = array.array('f', [.125,-.25] * (rate//20 + 3))
            for speed in (.1,10):
                for pitch in ('yes','no'):
                    actual = process(binary,data,rate,speed,pitch,257)
                    assert max(abs(x - (.125 if i%2==0 else -.25)) for i,x in enumerate(actual)) < 1e-6
        # Every speaker must use the same splices and the same filter, or a sound
        # between two of them moves. Noise makes any difference visible.
        rng = random.Random(51)
        mono = [rng.uniform(-.3,.3) for _ in range(20000)]
        for mask,width in ((0x4,1),(0x3,2),(0x3f,6),(0x63f,8)):
            for speed in (.5,1,1.7):
                for pitch in ('yes','no'):
                    data = array.array('f',[x*(1 if c%2==0 else -1) for x in mono for c in range(width)])
                    done = subprocess.run([str(binary),'48000',str(speed),'999',pitch,str(mask)],input=data.tobytes(),capture_output=True,timeout=30)
                    assert done.returncode == 0,(mask,speed,pitch,done.returncode)
                    out = array.array('f',done.stdout)
                    assert len(out) == math.floor(20000/speed+.5)*width
                    for c in range(width):
                        assert all(abs(a-b*(1 if c%2==0 else -1)) < 1e-6 for a,b in zip(out[c::width],out[0::width])),(mask,speed,pitch,c)
        for frames in (0,1,7,479,960):
            for pitch in ('yes','no'):
                for speed in (.1,10):
                    process(binary,array.array('f',[0.0]*frames*2),48000,speed,pitch,1)
        high = process(binary,signal(48000,.3,10000),48000,4,'no')
        lo = len(high)//5; hi = len(high)*4//5
        assert rms(high[lo:hi]) < .001, ('alias rejection',rms(high[lo:hi]))
        left = process(binary,signal(48000,.3,997,'silent'),48000,.25,'yes')
        assert max(map(abs,left[1::2])) == 0, 'channel crosstalk'
        print(f'PASS {binary.name}: 0.1–10x duration/pitch, identity, stereo, packet splits, wrap, edge rates, EOF and antialiasing',flush=True)


if __name__ == '__main__':
    main()
