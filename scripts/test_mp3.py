#!/usr/bin/env python3
"""Exercise the native frame decoder, MP3 presentation timeline and player."""
import argparse
from array import array
import hashlib
import json
import os
import math
from pathlib import Path
import subprocess
import sys
import tempfile


def run(args, **kwargs):
    return subprocess.run(args, capture_output=True, check=True, timeout=90, **kwargs).stdout


def encode(ffmpeg, path, rate, channels, tagged=False, duration=1.1, vbr=False):
    left = "0.22*sin(2*PI*(173+750*t)*t)+0.2*sin(13000*t)*lt(mod(t,0.119),0.023)"
    right = "0.2*sin(2*PI*637*t)+0.16*sin(7300*t)*lt(mod(t,0.17),0.017)"
    expr = (left if channels == 1 else left+"|"+right).replace(",", r"\,")
    encoding = ["-q:a", "4"] if vbr else ["-b:a", "192k" if rate >= 32000 else "48k"]
    run([ffmpeg, "-v", "error", "-f", "lavfi", "-i", f"aevalsrc={expr}:s={rate}:d={duration}",
         "-c:a", "libmp3lame", *encoding, "-write_xing", str(int(tagged)),
         "-id3v2_version", "4" if tagged else "0", "-y", path])


def compare(actual, expected, label):
    assert len(actual) == len(expected) and actual, (label, len(actual), len(expected))
    a, b = array("f", actual), array("f", expected)
    error = sum((x-y)**2 for x, y in zip(a, b))
    power = sum(x*x for x in b)
    snr = math.inf if error == 0 else 10*math.log10(power/error)
    assert snr >= 100, (label, snr)
    print(f"{label}: {len(a)} values, {snr:.1f} dB")


def oracle(ffmpeg, path):
    return run([ffmpeg, "-v", "error", "-c:a", "mp3float", "-i", path, "-f", "f32le", "-"])


def invalid(args):
    result = subprocess.run(args, capture_output=True, timeout=30)
    assert result.returncode > 0, (args, result.returncode)
    return result.stdout


def tag_variants(decoder, root, path, pcm):
    data = path.read_bytes()
    xing = data.index(b"Xing")
    first = xing - 36
    assert data[first:first+2] == b"\xff\xfb"
    kbps = (0,32,40,48,56,64,80,96,112,128,160,192,224,256,320)

    def frame_size(header):
        return 144000 * kbps[header[2] >> 4] // 44100 + ((header[2] >> 1) & 1)

    end = first + frame_size(data[first:])
    frames = int.from_bytes(data[xing+8:xing+12], "big")
    flags = int.from_bytes(data[xing+4:xing+8], "big")
    encoder = xing+12 + (4 if flags & 2 else 0) + (100 if flags & 4 else 0) + (4 if flags & 8 else 0)
    assert data[encoder:encoder+4] in (b"Lavc", b"Lavf", b"LAME")
    delay = int.from_bytes(data[encoder+21:encoder+23], "big") >> 4
    path = root/"variant.mp3"

    assert flags & 1
    path.write_bytes(data[:xing+4] + (flags & ~1).to_bytes(4, "big")
                     + data[xing+12:end] + bytes(4) + data[end:])
    assert run([decoder, "--pcm", path]) == pcm
    at = len(pcm)//8 - 617
    assert run([decoder, "--seek", str(at), path]) == pcm[at*8:]

    audio = data[end:]
    path.write_bytes(audio)
    raw = run([decoder, "--raw", path])
    assert len(raw) == frames * 1152 * 8
    vbri = bytearray(data[:xing] + bytes(end-xing) + audio)
    vbri[xing:xing+6] = b"VBRI\x00\x01"
    vbri[xing+14:xing+18] = frames.to_bytes(4, "big")
    path.write_bytes(vbri)
    assert run([decoder, "--pcm", path]) == raw

    silence = audio[:4] + bytes(frame_size(audio)-4)
    path.write_bytes(audio + silence)
    drained = run([decoder, "--raw", path])
    padding = 17
    expected = drained[(delay+529)*8:(frames*1152+529-padding)*8]
    short_pad = bytearray(data)
    short_pad[encoder+22] &= 0xf0
    short_pad[encoder+23] = padding
    path.write_bytes(short_pad)
    assert run([decoder, "--pcm", path]) == expected
    at = len(expected)//8-113
    assert run([decoder, "--seek", str(at), path]) == expected[at*8:]


def formats(args, root):
    for i, rate in enumerate((44100, 48000, 32000, 22050, 24000, 16000, 11025, 12000, 8000)):
        channels = 1+i%2
        path = root/f"raw-{rate}.mp3"
        encode(args.ffmpeg, path, rate, channels, vbr=bool(i%2))
        compare(run([args.decoder, "--raw", path]), oracle(args.ffmpeg, path), path.stem)
    path = root/"long-vbr.mp3"
    encode(args.ffmpeg, path, 44100, 2, tagged=True, duration=6.3, vbr=True)
    pcm = run([args.decoder, "--pcm", path])
    compare(pcm, oracle(args.ffmpeg, path), "tagged VBR")
    tag_variants(args.decoder, root, path, pcm)
    count = len(pcm)//8
    for at in (0, 17, 1151, 64*1152+1, 193*1152-3, count-1, count, count+500):
        for flag in ("--seek", "--warm-seek"):
            assert run([args.decoder, flag, str(at), path]) == pcm[at*8:], (flag, at)
    other = root/"music.bin"
    tag = bytes.fromhex("04001000000010")
    other.write_bytes(path.read_bytes()+b"ID3"+tag+bytes(16)+b"3DI"+tag+b"TAG"+bytes(125))
    assert run([args.decoder, "--pcm", other]) == pcm
    invalid_file = root/"bad.mp3"
    for data in (b"ID3\x04\x00\x00\x7f\x7f\x7f\x7f", b"\xff\xfb\xfc\x00",
                 b"\xff\xfb\x00\xc0", path.read_bytes()[:-15]):
        invalid_file.write_bytes(data)
        invalid([args.decoder, "--pcm", invalid_file])
    raw = (root/"raw-44100.mp3").read_bytes()
    damaged = bytearray(raw)
    damaged[4:6] = b"\xff\x80"
    invalid_file.write_bytes(damaged)
    assert not invalid([args.decoder, "--raw", invalid_file])
    for offset, width, value in ((18, 12, 4095), (30, 9, 289), (51, 1, 1), (52, 5, 14)):
        side = (value << (136-offset-width)).to_bytes(17, "big")
        invalid_file.write_bytes(bytes.fromhex("fffb10c0") + side + bytes(83))
        assert not invalid([args.decoder, "--raw", invalid_file]), (offset, value)


def free_and_crc(args, root):
    wav = root/"original.wav"
    run([args.ffmpeg, "-v", "error", "-f", "lavfi", "-i", "sine=frequency=919:duration=1.17", wav])
    for name, flags in (("free", ["--freeformat", "-b", "400"]), ("crc", ["-p", "-b", "128"])):
        path = root/f"{name}.mp3"
        run([args.lame, "--silent", "-t", *flags, wav, path])
        ref = run([args.mpg123, "-q", "-s", "-e", "f32", "--no-gapless", "--no-infoframe", path])
        compare(run([args.decoder, "--raw", path]), ref, name)
        if name == "crc":
            b = bytearray(path.read_bytes())
            b[4] ^= 1
            path.write_bytes(b)
            assert not invalid([args.decoder, "--raw", path])
    # LAME's protected Info frame still places its marker at the normal
    # offset. The following audio frames use the two extra CRC bytes.
    tagged = root/"lame-tag.mp3"
    run([args.lame, "--silent", "-p", "-b", "128", wav, tagged])
    compare(run([args.decoder, "--pcm", tagged]), oracle(args.ffmpeg, tagged), "protected Info")


def vectors(args, root):
    corpus = Path(args.vectors)
    for name, digest in (
        ("he_free", "b55afc2a21492c4b3035d423f36fe87560ef34f65eb997da60af9b01f300362c"),
        ("he_mode", "fb90396d9bb13311be35284d061e19196830d213d823e05297b18172c88d90ce"),
        ("si_block", "1d12956840638bf6b81164fc510c3e8269eeb038a51dc4548469e21a71e52b69"),
        ("si_huff", "fda6d8a7d4e1df3cb17d3560b57013ef98abbf9c60d940455c2e3ebf63eae0ef"),
    ):
        assert hashlib.sha256((corpus/f"{name}.bit").read_bytes()).hexdigest() == digest, name
    # The published bitstream ends with a 23-byte partial frame. The
    # PCM reference covers exactly the preceding 216 complete frames.
    stream = (corpus/"compl.bit").read_bytes()
    ref = (corpus/"compl.pcm").read_bytes()
    assert hashlib.sha256(stream).hexdigest() == "3b93f3675821a5af4826abcff7097fa2e42efcc46154e02c992995f7e31dbc8e"
    assert hashlib.sha256(ref).hexdigest() == "b33610eba44b3c1c0eb2dbc90bd55aba8c57e82c71b133266780d7182e2d994e"
    path = root/"sweep.mp3"
    path.write_bytes(stream[:216*192])
    decoded = array("f", run([args.decoder, "--raw", path]))
    reference = array("h", ref)
    if sys.byteorder == "big":
        reference.byteswap()
    assert len(decoded) == len(reference)
    diffs = [x-y/32768 for x,y in zip(decoded,reference)]
    rms = math.sqrt(sum(v*v for v in diffs)/len(diffs))
    peak = max(map(abs,diffs))
    assert rms < 2**-15/math.sqrt(12) and peak <= 2**-14, (rms,peak)
    print(f"MPEG-1 accuracy sweep: RMS {rms:.8g}, peak {peak:.8g}")
    assert invalid([args.decoder, "--raw", corpus/"compl.bit"]) == decoded.tobytes()
    if args.mpg123:
        for name in ("he_mode", "he_free"):
            path = corpus/f"{name}.bit"
            float_pcm = run([args.mpg123, "-q", "-s", "-e", "f32", "--no-gapless", path])
            compare(run([args.decoder, "--raw", path]), float_pcm, name)
    for name in ("si_block", "si_huff"):
        p = corpus/f"{name}.bit"
        compare(run([args.decoder, "--raw", p]), oracle(args.ffmpeg,p), name)


def fields(values):
    return "".join(format(value, f"0{width}b") for value,width in values)


def lsf_intensity(args, root):
    for rate,version,index in ((22050,2,0),(8000,0,2)):
        for block,mixed,mode in ((0,0,3),(2,0,3),(2,1,1)):
            header = bytes([255,0xe3|(version<<3),0x80|(index<<2),0x40|(mode<<4)])
            side = "0"*10
            main = ""
            for ch in (0,1):
                pairs = 0 if ch else 108
                count = 7 if block == 0 else (6 if mixed else 12)
                payload = ("01"*count if ch else "")+"00000"*pairs
                side += fields([(len(payload),12),(pairs,9),(185,8),(145 if ch else 0,9),(int(bool(block)),1)])
                side += (fields([(block,2),(mixed,1),(1,5),(1,5),(0,9)]) if block else
                         fields([(1,5),(1,5),(1,5),(0,7)]))
                side += "00"
                main += payload
            n = 72000*64//rate-4
            frame = header+int((side+main).ljust(n*8,"0"),2).to_bytes(n,"big")
            path = root/"intensity.mp3"
            path.write_bytes(frame*8)
            if rate == 8000 and mixed:
                if not args.mpg123:
                    continue
                ref = run([args.mpg123,"-q","-s","-e","f32",path])
            else:
                ref = oracle(args.ffmpeg,path)
            compare(run([args.decoder,"--raw",path]),ref,f"intensity {rate}/{block}/{mixed}/{mode}")
    pairs = 51
    payload = "1"*(pairs-1)+"010"
    side = fields([(0,8),(0,1),(len(payload),12),(pairs,9),(210,8),(0,9),
                   (1,1),(2,2),(1,1),(1,5),(0,5),(0,9),(0,2)])
    path = root/"mixed8k.mp3"
    path.write_bytes((bytes.fromhex("ffe388c0")+int((side+payload).ljust(572*8,"0"),2).to_bytes(572,"big"))*4)
    if args.mpg123:
        compare(run([args.decoder,"--raw",path]),run([args.mpg123,"-q","-s","-e","f32",path]),"8 kHz mixed region")


def allocations(args, root):
    for rate, channels in ((44100,2),(8000,1)):
        path = root/"audio.mp3"
        encode(args.ffmpeg,path,rate,channels)
        counts = []
        for mode in ("--verify","--verify-twice"):
            trace = root/"allocations.jsonl"
            trace.unlink(missing_ok=True)
            run([args.audit,mode,path],env=dict(os.environ,YUGO_TRACE=str(trace)))
            events = map(json.loads,trace.read_text().splitlines())
            counts.append(next(e["value"] for e in events if e.get("name") == "allocations"))
        assert counts[0] == counts[1], (rate,counts)
        print(f"{rate} Hz, zero additional allocations on reset and second decode")


def playback(args, root):
    p = root/"audio.bin"
    encoded = root/"audio.mp3"
    encode(args.ffmpeg,encoded,32000,1,tagged=True,duration=0.3)
    encoded.rename(p)
    base = [args.player, "--media-engine", "native"]
    tracks = run([*base, "--list-tracks", p])
    assert b"[0] audio codec=mp3" in tracks and b"samples=9600 rate=32000" in tracks
    assert int(run([*base, "--probe", p])) == 9600
    for cmd in ([*base, "--audio-only", p], [*base, "--audio-only", "--aid", "0", p], [args.player, "--audio-only", p],
                [args.player, "--media-engine", "provider", "--audio-only", p]):
        assert b"Audio playback complete" in run(cmd)
    invalid([*base,"--audio-only","--aid","1",p])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg", required=True)
    for tool in ("decoder","lame","mpg123","vectors","player","audit"):
        parser.add_argument("--"+tool)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        if args.decoder:
            formats(args,root)
            lsf_intensity(args,root)
            if args.lame and args.mpg123:
                free_and_crc(args,root)
            if args.vectors:
                vectors(args,root)
        if args.audit:
            allocations(args,root)
        if args.player:
            playback(args,root)


if __name__ == "__main__":
    main()
