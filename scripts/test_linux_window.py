#!/usr/bin/env python3
"""Play files in a hidden Wayland desktop, press keys and look at the pictures.

Runs "mutter --headless" on its own D-Bus session, so nothing appears on the
user's screen. Keys go through mutter's remote desktop interface, and pictures of
the whole screen come from its screen cast. Needs mutter, PyGObject, GStreamer
with pipewiresrc, and FFmpeg.
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

WIDTH, HEIGHT = 1280, 720


class Desktop:
    def __init__(self, folder, scale=1):
        import gi
        gi.require_version("Gst", "1.0")
        from gi.repository import Gio, GLib, Gst
        self.Gio, self.GLib, self.Gst = Gio, GLib, Gst
        Gst.init(None)
        self.name = f"bulga-test-{os.getpid()}"
        self.log = open(folder / "mutter.log", "w")
        self.mutter = subprocess.Popen(
            ["mutter", "--headless", "--wayland", "--no-x11", "--wayland-display", self.name,
             "--virtual-monitor", f"{WIDTH}x{HEIGHT}"], stdout=self.log, stderr=self.log)
        self.bus = Gio.bus_get_sync(Gio.BusType.SESSION)
        for _ in range(100):
            try:
                path, = self.call("RemoteDesktop", "", "RemoteDesktop", "CreateSession", None)
                break
            except GLib.Error:
                time.sleep(0.1)
        else:
            sys.exit("mutter did not start:\n" + (folder / "mutter.log").read_text())
        self.remote = path
        if scale != 1:
            self.zoom(scale)
        ident = self.bus.call_sync("org.gnome.Mutter.RemoteDesktop", path, "org.freedesktop.DBus.Properties", "Get",
            GLib.Variant("(ss)", ("org.gnome.Mutter.RemoteDesktop.Session", "SessionId")), None, 0, -1, None).unpack()[0]
        cast, = self.call("ScreenCast", "", "ScreenCast", "CreateSession",
            GLib.Variant("(a{sv})", ({"remote-desktop-session-id": GLib.Variant("s", ident)},)))
        self.stream, = self.call("ScreenCast", cast, "ScreenCast.Session", "RecordMonitor",
            GLib.Variant("(sa{sv})", ("", {"cursor-mode": GLib.Variant("u", 0)})))
        nodes = []
        self.bus.signal_subscribe(None, "org.gnome.Mutter.ScreenCast.Stream", "PipeWireStreamAdded", self.stream, None, 0,
            lambda *a: nodes.append(a[5].unpack()[0]))
        self.session("Start", None)
        context = GLib.MainContext.default()
        until = time.time() + 5
        while not nodes and time.time() < until:
            context.iteration(False)
            time.sleep(0.01)
        self.pipe = Gst.parse_launch(
            f"pipewiresrc path={nodes[0]} always-copy=true keepalive-time=100 ! videoconvert ! "
            "video/x-raw,format=RGB ! appsink name=s max-buffers=1 drop=true sync=false")
        # The virtual keyboard and pointer appear with their first event, which no window sees.
        self.key(KEYS["shift"])
        self.move(1, 1)
        self.sink = self.pipe.get_by_name("s")
        self.pipe.set_state(Gst.State.PLAYING)

    def call(self, service, path, interface, method, value):
        return self.bus.call_sync(f"org.gnome.Mutter.{service}", path or f"/org/gnome/Mutter/{service}",
            f"org.gnome.Mutter.{interface}", method, value, None, 0, -1, None).unpack()

    def zoom(self, scale):
        def display(method, value):
            return self.bus.call_sync("org.gnome.Mutter.DisplayConfig", "/org/gnome/Mutter/DisplayConfig",
                "org.gnome.Mutter.DisplayConfig", method, value, None, 0, -1, None).unpack()
        serial, monitors, _, _ = display("GetCurrentState", None)
        mode = next(m for m in monitors[0][1] if m[6].get("is-current"))
        scale = min(mode[5], key=lambda s: abs(s - scale))
        display("ApplyMonitorsConfig", self.GLib.Variant("(uua(iiduba(ssa{sv}))a{sv})",
            (serial, 1, [(0, 0, scale, 0, True, [(monitors[0][0][0], mode[0], {})])], {})))

    def session(self, method, value):
        return self.call("RemoteDesktop", self.remote, "RemoteDesktop.Session", method, value)

    def key(self, code, *held):
        for c in held + (code,):
            self.session("NotifyKeyboardKeycode", self.GLib.Variant("(ub)", (c, True)))
        for c in (code,) + held[::-1]:
            self.session("NotifyKeyboardKeycode", self.GLib.Variant("(ub)", (c, False)))

    def move(self, x, y):
        self.session("NotifyPointerMotionAbsolute", self.GLib.Variant("(sdd)", (self.stream, x, y)))

    def click(self):
        for down in (True, False):
            self.session("NotifyPointerButton", self.GLib.Variant("(ib)", (0x110, down)))

    def picture(self):
        self.sink.emit("try-pull-sample", 0)
        sample = self.sink.emit("try-pull-sample", 2 * self.Gst.SECOND)
        if sample is None:
            return None
        caps = sample.get_caps().get_structure(0)
        w, h = caps.get_value("width"), caps.get_value("height")
        data = sample.get_buffer().extract_dup(0, sample.get_buffer().get_size())
        stride = len(data) // h
        return w, h, b"".join(data[y * stride:y * stride + w * 3] for y in range(h))

    def close(self):
        self.pipe.set_state(self.Gst.State.NULL)
        self.mutter.terminate()
        self.mutter.wait(10)


def save(picture, path):
    w, h, data = picture
    subprocess.run(["ffmpeg", "-v", "error", "-y", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{w}x{h}", "-i", "-", str(path)],
                   input=data, check=True)


PATCHES = [(16, 128, 128), (235, 128, 128), (126, 128, 128), (60, 110, 150), (81, 90, 240), (145, 54, 34), (41, 240, 110), (170, 100, 140)]
KEYS = {"q": 16, "p": 25, "s": 31, "f": 33, "c": 46, "m": 50, "space": 57, "right": 106, "shift": 42, "g": 34, "o": 24, "control": 29, "h": 35, "l": 38, "d": 32}


def ffmpeg(*command, data=None):
    subprocess.run(["ffmpeg", "-v", "error", "-y", *map(str, command)], input=data, check=True)


def make_clip(path, width, height, matrix, primaries, transfer, seconds=20, patches=PATCHES):
    stripe = width // len(PATCHES)
    y = bytes(patches[min(x // stripe, 7)][0] for x in range(width)) * height
    chroma = [bytes(patches[min(2 * x // stripe, 7)][c] for x in range(width // 2)) * (height // 2) for c in (1, 2)]
    raw = path.with_suffix(".yuv")
    raw.write_bytes(y + chroma[0] + chroma[1])
    # Colours given as output options would make FFmpeg convert the samples.
    ffmpeg("-stream_loop", seconds * 25 - 1, "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{width}x{height}", "-r", 25, "-i", raw,
           "-f", "lavfi", "-t", seconds, "-i", "sine=440", "-c:v", "ffv1", "-c:a", "flac",
           "-vf", f"setparams=range=tv:colorspace={matrix}:color_primaries={primaries}:color_trc={transfer}", path)
    first = subprocess.run(["ffmpeg", "-v", "error", "-i", str(path), "-frames:v", "1", "-f", "rawvideo", "-"], capture_output=True, check=True).stdout
    check(first == raw.read_bytes(), "FFmpeg changed the test clip")


def expected(patch, matrix, primaries, transfer):
    from test_color import COEFFICIENTS, conversion, decode
    kr, kb = COEFFICIENTS[matrix]
    y, u, v = (patch[0] - 16) / 219, (patch[1] - 128) / 224, (patch[2] - 128) / 224
    r, b = y + 2 * (1 - kr) * v, y + 2 * (1 - kb) * u
    g = (y - kr * r - kb * b) / (1 - kr - kb)
    light = [decode(x, transfer) for x in (r, g, b)]
    light = [sum(a * x for a, x in zip(row, light)) for row in conversion(primaries)]
    code = [min(1, max(0, x)) for x in light]
    return [255 * (12.92 * x if x <= .0031308 else 1.055 * x ** (1 / 2.4) - .055) for x in code]


def read_png(path):
    size = subprocess.run(["ffprobe", "-v", "error", "-show_entries", "stream=width,height", "-of", "csv=p=0", str(path)],
                          capture_output=True, text=True, check=True).stdout.strip().split(",")
    data = subprocess.run(["ffmpeg", "-v", "error", "-i", str(path), "-f", "rawvideo", "-pix_fmt", "rgb24", "-"], capture_output=True, check=True).stdout
    return int(size[0]), int(size[1]), data


def pixel(picture, x, y):
    at = (y * picture[0] + x) * 3
    return picture[2][at:at + 3]


class Player:
    def __init__(self, binary, desktop, folder, *arguments, programs=None):
        self.desktop, self.folder = desktop, folder
        folder.mkdir()
        environment = dict(os.environ, WAYLAND_DISPLAY=desktop.name, XDG_CONFIG_HOME=str(folder / "config"))
        environment.pop("DISPLAY", None)
        if programs:
            environment["PATH"] = f"{programs}:{environment['PATH']}"
        self.log = open(folder / "log", "w+")
        self.process = subprocess.Popen([binary, "--stats", "--volume", "0", "--screenshot-folder", str(folder / "shots"),
            *map(str, arguments)], env=environment, stdout=self.log, stderr=self.log)

    def until(self, what, test, seconds=6):
        end = time.time() + seconds
        while time.time() < end:
            if self.process.poll() is not None:
                self.fail(f"left with {self.process.returncode} while waiting for {what}")
            result = test()
            if result:
                return result
            time.sleep(0.05)
        self.fail(f"no {what}")

    def fail(self, message):
        picture = self.desktop.picture()
        if picture:
            save(picture, self.folder / "failure.png")
        self.log.flush()
        self.process.kill()
        raise SystemExit(f"{self.folder.name}: {message}\n" + (self.folder / "log").read_text()[-3000:])

    def picture(self, test):
        def look():
            picture = self.desktop.picture()
            return picture if picture and test(picture) else None
        return look

    def quit(self):
        self.desktop.key(KEYS["q"])
        self.until_exit()

    def until_exit(self):
        try:
            code = self.process.wait(6)
        except subprocess.TimeoutExpired:
            self.fail("did not quit")
        if code:
            self.fail(f"exit code {code}")
        self.log.flush()
        return (self.folder / "log").read_text()


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def screenshot(player, count):
    player.desktop.key(KEYS["c"])
    shots = player.folder / "shots"
    path = player.until("screenshot", lambda: len(list(shots.glob("*.png"))) == count and max(shots.glob("*.png"), key=lambda p: p.stat().st_mtime_ns))
    time.sleep(0.3)
    return read_png(path)


def test_colors(binary, desktop, folder):
    worst = 0
    for name, matrix, primaries, transfer, codes in [
            ("hd", "bt709", "bt709", "bt709", (1, 1, 1)), ("sd", "smpte170m", "smpte170m", "smpte170m", (6, 6, 6)),
            ("uhd", "bt2020nc", "bt2020", "bt2020-10", (9, 9, 14))]:
        clip = folder / f"{name}.mkv"
        make_clip(clip, 640, 360, matrix, primaries, transfer, 8)
        player = Player(binary, desktop, folder / name, "--resume", "no", "--dither", "none", "--gamut", "clip", clip)
        white = expected(PATCHES[1], *codes)
        player.until("picture", player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, WIDTH // 2 - 960 * 5 // 16, HEIGHT // 2), white)) < 3))
        width, height, data = screenshot(player, 1)
        check((width, height) == (640, 360), f"{name}: screenshot of {width}x{height}")
        for i, patch in enumerate(PATCHES):
            got, want = pixel((width, height, data), 80 * i + 40, 180), expected(patch, *codes)
            error = max(abs(a - b) for a, b in zip(got, want))
            worst = max(worst, error)
            check(error <= 2, f"{name}: patch {patch} is {tuple(got)}, not {[round(x, 1) for x in want]}")
        player.quit()
    print(f"colours: largest error {worst:.2f} of 255")


def test_hdr(binary, desktop, folder, native):
    clip = folder / "hdr.mkv"
    codes = (0, .1499, .3014, .4403, .5081, .5807, .7518, 1)
    make_clip(clip, 640, 360, "bt2020nc", "bt2020", "smpte2084", 8, [(round(16 + 219 * c), 128, 128) for c in codes])
    seen = {}
    for name, options in [("auto", ()), ("tone-map", ("--hdr", "tone-map")), *([("native", ("--hdr", "native"))] if native else [])]:
        player = Player(binary, desktop, folder / f"hdr-{name}", "--resume", "no", *options, clip)
        def stripes(p):
            return [pixel(p, WIDTH // 2 - 480 + 120 * i + 60, HEIGHT // 2) for i in range(8)]
        player.until("statistics", lambda: "section=video" in (player.folder / "log").read_text())
        screenshot(player, 1)
        last = []
        def settled(p):
            last.append(stripes(p))
            return last[-1][7][1] > 200 and len(last) > 3 and last[-1] == last[-4]
        seen[name] = [s[1] for s in stripes(player.until("picture", player.picture(settled)))]
        player.quit()
    check(seen["auto"] == seen["tone-map"], f"hdr: auto shows {seen['auto']}, tone-map {seen['tone-map']}")
    for name, light in seen.items():
        check(all(a <= b for a, b in zip(light, light[1:])) and light[5] > light[3] > light[2] > light[1], f"hdr: {name} shows {light}")
    player = Player(binary, desktop, folder / "hdr-reject", "--hdr", "reject", clip)
    check(player.process.wait(6) == 1, "hdr: reject played the clip")
    print("HDR:", "; ".join(f"{name} {light}" for name, light in seen.items()))


def test_controls(binary, desktop, folder):
    clip = folder / "controls.mkv"
    make_clip(clip, 1920, 1080, "bt709", "bt709", "bt709", 20)
    subtitle = folder / "controls.srt"
    subtitle.write_text("1\n00:00:00,000 --> 00:00:20,000\nHello from Linux\n")
    desktop.move(5, 5)
    player = Player(binary, desktop, folder / "controls", "--resume", "no", clip)
    # The window is 960x540 in the middle of the screen, except for its title bar.
    # Wait for the clip's own colour: the desktop behind it is not black either.
    brown = expected(PATCHES[3], 1, 1, 1)
    before = player.until("picture", player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, WIDTH // 2 - 60, HEIGHT // 2 - 100), brown)) < 4))
    time.sleep(1)
    before = desktop.picture() or before
    with_text = screenshot(player, 1)
    desktop.key(KEYS["c"], KEYS["shift"])
    shots = folder / "controls" / "shots"
    player.until("second screenshot", lambda: len(list(shots.glob("*.png"))) == 2)
    time.sleep(0.3)
    plain = read_png(max(shots.glob("*.png"), key=lambda p: p.stat().st_mtime_ns))
    check(with_text[:2] == plain[:2] == (1920, 1080), "screenshots have the wrong size")
    changed = [i // 3 // 1920 for i in range(0, len(plain[2]), 3) if plain[2][i] != with_text[2][i]]
    check(len(changed) > 1000 and min(changed) > 800, "the subtitle is missing from the screenshot")
    desktop.move(WIDTH // 2, HEIGHT // 2)
    desktop.key(KEYS["space"])
    time.sleep(0.6)
    paused = player.until("controls", lambda: desktop.picture())
    save(paused, folder / "controls" / "paused.png")
    changed = sum(a != b for a, b in zip(before[2], paused[2]))
    check(changed > 3000, f"the controls are missing ({changed} bytes changed)")
    desktop.key(KEYS["f"])
    full = player.until("full screen", player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, 240, 3), expected(PATCHES[1], 1, 1, 1))) < 4))
    save(full, folder / "controls" / "full.png")
    desktop.key(KEYS["f"])
    player.until("window", player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, 240, 3), expected(PATCHES[1], 1, 1, 1))) > 20))
    desktop.key(KEYS["space"])
    time.sleep(0.5)
    desktop.move(WIDTH // 2, 586)
    desktop.click()
    time.sleep(0.7)
    desktop.key(KEYS["right"])
    time.sleep(0.7)
    desktop.key(KEYS["q"], KEYS["control"])
    log = player.until_exit()
    position = float(re.findall(r"section=audio .*position_s=(\S+)", log)[-1])
    check(15 <= position < 17.5, f"seeking led to {position} s")
    print("subtitles, controls and full screen: good")


def test_list(binary, desktop, folder):
    clips = [folder / "first.mkv", folder / "second.mkv"]
    make_clip(clips[0], 640, 360, "bt709", "bt709", "bt709", 1)
    make_clip(clips[1], 640, 360, "bt709", "bt709", "bt709", 1, PATCHES[::-1])
    player = Player(binary, desktop, folder / "list", *clips)
    left = lambda patch: player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, 220, HEIGHT // 2), expected(patch, 1, 1, 1))) < 4)
    player.until("first file", left(PATCHES[0]))
    player.until("second file", left(PATCHES[-1]))
    player.quit()
    song = folder / "song.flac"
    ffmpeg("-f", "lavfi", "-t", 6, "-i", "sine=440", "-metadata", "title=A Song", "-metadata", "artist=An Artist", song)
    player = Player(binary, desktop, folder / "song", song)
    near = lambda p, x, y, rgb: max(abs(a - b) for a, b in zip(pixel(p, x, y), rgb)) < 3
    cover = player.until("cover", player.picture(lambda p: near(p, 200, HEIGHT // 2, (18, 20, 26)) and near(p, WIDTH // 2, HEIGHT // 2 - 50, (33, 38, 46))))
    check(sum(pixel(cover, x, y)[0] > 200 for y in range(500, 540) for x in range(400, 880)) > 100, "the title is missing")
    save(cover, folder / "song" / "cover.png")
    player.quit()
    print("list and sound file: good")


def test_media(binary, desktop, folder):
    from gi.repository import Gio, GLib
    clips = [folder / "media one é.mkv", folder / os.fsdecode(b"media two \xff.mkv")]
    for clip in clips:
        make_clip(clip, 320, 180, "bt709", "bt709", "bt709", 20)
    player = Player(binary, desktop, folder / "media", "--resume", "no", *clips)
    name, path = f"org.mpris.MediaPlayer2.BulgaWatch.instance{player.process.pid}", "/org/mpris/MediaPlayer2"
    changes, jumps = {}, []
    desktop.bus.signal_subscribe(name, None, None, path, None, 0,
        lambda _bus, _name, _path, _interface, signal, value:
            jumps.append(value.unpack()[0]) if signal == "Seeked" else changes.update(value.unpack()[1]))
    def call(interface, method, value=None):
        return desktop.bus.call_sync(name, path, interface, method, value, None, 0, 2000, None).unpack()
    def get(key, interface="org.mpris.MediaPlayer2.Player"):
        return call("org.freedesktop.DBus.Properties", "Get", GLib.Variant("(ss)", (interface, key)))[0]
    def press(method, value=None):
        call("org.mpris.MediaPlayer2.Player", method, value)
    def reaches(key, wanted):
        def look():
            while GLib.MainContext.default().iteration(False):
                pass
            try:
                return wanted(get(key))
            except GLib.Error:
                return False
        player.until(f"{key} over D-Bus", look)
    reaches("PlaybackStatus", lambda s: s == "Playing")
    check(get("Identity", "org.mpris.MediaPlayer2") == "BulgaWatch", "media: identity")
    data = get("Metadata")
    check(data["xesam:title"] == "media one é" and abs(data["mpris:length"] - 20e6) < 1e5, f"media: {data}")
    check((get("CanGoNext"), get("CanGoPrevious"), get("CanSeek")) == (True, False, True), "media: abilities")
    reaches("Position", lambda x: x > 500000)
    press("Pause"); reaches("PlaybackStatus", lambda s: s == "Paused")
    press("Pause"); time.sleep(0.2); check(get("PlaybackStatus") == "Paused", "media: a second pause played")
    at = get("Position"); time.sleep(0.3); check(get("Position") == at, "media: the position moves while paused")
    press("PlayPause"); reaches("PlaybackStatus", lambda s: s == "Playing")
    press("SetPosition", GLib.Variant("(ox)", (data["mpris:trackid"], 8000000))); reaches("Position", lambda x: 8000000 <= x < 9500000)
    press("SetPosition", GLib.Variant("(ox)", ("/not/this", 1000000)))
    press("Seek", GLib.Variant("(x)", (4000000,))); reaches("Position", lambda x: 12000000 <= x < 15000000)
    call("org.freedesktop.DBus.Properties", "Set", GLib.Variant("(ssv)", ("org.mpris.MediaPlayer2.Player", "Rate", GLib.Variant("d", 1.5))))
    reaches("Rate", lambda x: x == 1.5)
    check(len(jumps) >= 2 and "Rate" in changes, f"media: signals {jumps} {changes}")
    changes.clear()
    press("Next"); reaches("Metadata", lambda m: m["xesam:title"] == "Video")
    reaches("PlaybackStatus", lambda s: s == "Playing")
    check((get("CanGoNext"), get("CanGoPrevious")) == (False, True) and "Metadata" in changes, f"media: {changes}")
    press("Next"); time.sleep(0.2); check(get("PlaybackStatus") == "Playing", "media: Next ended the last file")
    try:
        press("OpenUri", GLib.Variant("(s)", ("file:///x",))); check(False, "media: opened an address")
    except GLib.Error:
        pass
    call("org.mpris.MediaPlayer2", "Quit"); player.until_exit()
    print("media keys: good")


def test_dialogs(binary, desktop, folder):
    clip = folder / "long.mkv"
    make_clip(clip, 640, 360, "bt709", "bt709", "bt709", 20)
    programs = folder / "programs"
    programs.mkdir()
    zenity = programs / "zenity"
    zenity.write_text(f'#!/bin/sh\ncase "$1" in --entry) echo 0:12;; *) echo "{folder}/second.mkv";; esac\n')
    zenity.chmod(0o755)
    player = Player(binary, desktop, folder / "dialogs", "--resume", "no", clip, programs=programs)
    left = lambda patch: player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, 220, HEIGHT // 2), expected(patch, 1, 1, 1))) < 4)
    player.until("first file", player.picture(lambda p: pixel(p, 330, HEIGHT // 2)[0] > 250))
    desktop.key(KEYS["g"])
    def position():
        found = re.findall(r"section=audio .*position_s=(\S+)", (folder / "dialogs" / "log").read_text())
        return found and float(found[-1]) >= 12
    player.until("jump to 12 s", position)
    desktop.key(KEYS["o"], KEYS["control"])
    player.until("opened file", left(PATCHES[-1]))
    player.quit()
    print("dialogs: good")


def test_effects(binary, desktop, folder, compiler):
    from compile_shader import compile_shader, ROOT
    clip = folder / "effects.mkv"
    make_clip(clip, 640, 360, "bt709", "bt709", "bt709", 20)
    invert = folder / "invert.yugo"
    invert.write_text("func hook(_ image: gpu.TextureRead<gpu.Rgba16Float>, _ uv: simd.Vector<f32, 2>, _ p: HookParameters) -> simd.Vector<f32, 4> { "
        "let v = image.sample(gpu.LinearClampToEdge(), at: uv); return [1.0 - v[0], 1.0 - v[1], 1.0 - v[2], 1.0] }\n")
    package = folder / "effect.bulgashader"
    compile_shader(compiler, ROOT / "examples/shaders/exposure.yugo", package)
    lut = folder / "swap.cube"
    lut.write_text("LUT_3D_SIZE 2\n" + "".join(f"{b} {g} {r}\n" for b in (0, 1) for g in (0, 1) for r in (0, 1)))
    player = Player(binary, desktop, folder / "effects", "--resume", "no", "--osd", "no", "--scale", "ewa-lanczossharp", "--dither", "blue-noise",
        "--shader", package, "--shader-params", "0.5,0,0,0", "--lut", lut, clip)
    linear = [x / 255 / 12.92 if x <= .04045 * 255 else ((x / 255 + .055) / 1.055) ** 2.4 for x in expected(PATCHES[3], 1, 1, 1)]
    code = lambda x: 255 * (12.92 * x if x <= .0031308 else 1.055 * x ** (1 / 2.4) - .055)
    def shows(what, light, wait=6):
        want = [code(x) for x in light]
        return player.until(what, player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, WIDTH // 2 - 60, HEIGHT // 2), want)) < 3), wait)
    save(shows("shader and LUT", [x / 2 for x in linear[::-1]]), folder / "effects" / "shown.png")
    desktop.key(KEYS["l"])
    shows("LUT off", [x / 2 for x in linear])
    compile_shader(compiler, invert, package)
    desktop.key(KEYS["h"], KEYS["shift"])
    shows("changed shader", [1 - x for x in linear])
    package.write_text("broken")
    desktop.key(KEYS["h"], KEYS["shift"])
    time.sleep(0.5)
    shows("the shader from before", [1 - x for x in linear])
    desktop.key(KEYS["h"])
    shows("shader off", linear)
    desktop.key(KEYS["d"])
    desktop.key(KEYS["f"])
    player.until("full screen", player.picture(lambda p: max(abs(a - b) for a, b in zip(pixel(p, 240, 3), expected(PATCHES[1], 1, 1, 1))) < 4))
    shows("debanding", linear)
    width, height, data = screenshot(player, 1)
    check((width, height) == (640, 360) and max(abs(a - code(b)) for a, b in zip(pixel((width, height, data), 280, 180), linear)) <= 2, "wrong screenshot")
    desktop.key(KEYS["q"])
    check("Shader reload failed" in player.until_exit(), "nothing reports the broken shader")
    print("shaders, LUT and debanding: good")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("player", type=Path)
    parser.add_argument("--keep", type=Path, help="leave clips, pictures and logs in this new folder")
    parser.add_argument("--compiler", type=Path, help="yugoc, to test shaders too; needs drawing with Vulkan")
    parser.add_argument("--cpu", action="store_true", help="the player draws without Vulkan, which excludes --hdr native")
    arguments = parser.parse_args()
    folder = arguments.keep or Path(tempfile.mkdtemp(prefix="bulga-window-"))
    folder.mkdir(exist_ok=True)
    desktop = Desktop(folder)
    try:
        for test in (test_colors, test_controls, test_list, test_media, test_dialogs):
            test(str(arguments.player.resolve()), desktop, folder)
        test_hdr(str(arguments.player.resolve()), desktop, folder, not arguments.cpu)
        if arguments.compiler:
            test_effects(str(arguments.player.resolve()), desktop, folder, arguments.compiler)
    finally:
        desktop.close()
        if not arguments.keep:
            shutil.rmtree(folder)


def isolated(main):
    if os.environ.get("BULGA_TEST_BUS") != "1":
        # A session of its own without any services, which could touch the user's files and mounts.
        with tempfile.TemporaryDirectory(prefix="bulga-run-") as runtime:
            os.symlink(Path(os.environ["XDG_RUNTIME_DIR"]) / "pipewire-0", Path(runtime) / "pipewire-0")
            config = Path(runtime) / "bus.conf"
            config.write_text('<busconfig><type>session</type><listen>unix:tmpdir=/tmp</listen><auth>EXTERNAL</auth>'
                '<policy context="default"><allow send_destination="*" eavesdrop="true"/><allow eavesdrop="true"/><allow own="*"/></policy></busconfig>')
            environment = dict(os.environ, BULGA_TEST_BUS="1", XDG_RUNTIME_DIR=runtime, GIO_USE_VFS="local")
            sys.exit(subprocess.run(["dbus-run-session", f"--config-file={config}", "--", sys.executable, *sys.argv], env=environment).returncode)
    main()


if __name__ == "__main__":
    isolated(main)
