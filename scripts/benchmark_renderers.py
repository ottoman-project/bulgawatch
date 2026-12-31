#!/usr/bin/env python3
"""Compare the real Bulga and libplacebo offscreen GPU paths."""
import argparse
import base64
from dataclasses import asdict, dataclass
import hashlib
import html
import json
import math
import os
from pathlib import Path
import platform
import struct
import subprocess
import tempfile
import zlib

import numpy as np


@dataclass(frozen=True)
class Case:
    scene: str
    feature: str
    source: int = 1920
    target: int = 1920

    @property
    def name(self):
        return f"{self.scene}-{self.feature}"


CASES = [
    Case("up", "lanczos", target=3840),
    Case("up", "ewa", target=3840),
    Case("up", "ewa-sigmoid", target=3840),
    Case("down", "lanczos", source=3840),
    Case("gradient", "base"), Case("gradient", "deband"),
    Case("chroma", "base"), Case("chroma", "bicubic"),
    Case("hdr", "bt2390"),
]
BACKENDS = ("bulga", "libplacebo")
ARTIFACTS = {
    "up": ("halo_pct_step", "Peak halo as a percentage of the edge step"),
    "down": ("alias_std_codes", "Residual aliasing, standard deviation in 8-bit codes"),
    "gradient": ("steps_over_0.75_pct", "Percentage of horizontal steps above 0.75 code"),
    "chroma": ("detail_rmse_codes", "Chroma detail RGB error, RMS in 8-bit codes"),
    "hdr": ("max_error_nits", "Maximum absolute channel error in nits"),
}


def srgb(linear):
    x = np.clip(linear, 0, 1)
    return np.where(x <= .0031308, 12.92 * x, 1.055 * x ** (1 / 2.4) - .055)


def pq(nits):
    v = (nits / 10000) ** (2610 / 16384)
    return ((3424 / 4096 + 2413 / 128 * v) / (1 + 2392 / 128 * v)) ** (2523 / 32)


def bt2390(signal):
    black = pq(0)
    span = pq(1000) - black
    peak = (pq(100) - black) / span
    knee = 1.5 * peak - .5
    x = np.clip((signal - black) / span, 0, 1)
    t = np.maximum(0, (x - knee) / (1 - knee))
    y = x + t**2 * (3 * (peak - knee) - 2 * (1 - knee) +
                    t * ((1 - knee) - 2 * (peak - knee)))
    v = (y * span + black) ** (32 / 2523)
    return 10000 * (np.maximum(v - 3424 / 4096, 0) / (2413 / 128 - 2392 / 128 * v)) ** (16384 / 2610)


def centers(width):
    return ((np.arange(width) + .5) * 1920 / width,
            (np.arange(width * 9 // 16)[:, None] + .5) * 1920 / width)


def scale_chart(scene, width):
    x, y = centers(width)
    a, b, c, _ = np.split(y, 4)
    result = np.empty((len(y), width), dtype=np.float32)
    n = len(a)
    result[:n] = np.where(x < 960, .12, .68)
    result[n:2*n] = np.where(x < 960 + (b - 405) * .37, .12, .68)
    result[2*n:3*n] = .4 + .28 * np.sin(2 * np.pi * (.26 * x + .19 * c))
    freq = .75 if scene == "down" else .42
    result[3*n:] = .4 if freq >= width / 3840 else .4 + .28 * np.sin(2 * np.pi * freq * x)
    return srgb(result)


def chroma(width):
    x, y = centers(width)
    edge = np.where(x < 960 + (y - 270) * .25, -1, 1)
    cb = np.where(y < 540, .17 * edge, .17 * np.sin(2 * np.pi * (.16 * x + .08 * y)))
    cr = np.where(y < 540, -.13 * edge, .13 * np.cos(2 * np.pi * (.09 * x - .15 * y)))
    return cb, cr


def hdr_codes(width):
    return np.rint(876 * np.linspace(0, pq(1000), width))


def fixture(case):
    w, h = case.source, case.source * 9 // 16
    u = v = np.full((h // 2, w // 2), 128, np.uint8)
    if case.scene in ("up", "down"):
        y = np.rint(16 + 219 * scale_chart(case.scene, w)).astype("u1")
        ref = scale_chart(case.scene, case.target)
    elif case.scene == "gradient":
        x, row = centers(w)
        ref = .2 + .5 * x / 1920 + .1 * row / 1080
        y = np.rint(16 + 219 * ref).astype("u1")
    elif case.scene == "chroma":
        y = np.full((h, w), 126, np.uint8)
        u, v = (np.rint(128 + 224 * z).astype("u1") for z in chroma(w // 2))
        cb, cr = chroma(w)
        luma, kr, kb = 110 / 219, .2126, .0722
        r, b = luma + 2 * (1 - kr) * cr, luma + 2 * (1 - kb) * cb
        ref = np.stack((r, (luma - kr * r - kb * b) / (1 - kr - kb), b), axis=2)
    elif case.scene == "hdr":
        codes = hdr_codes(w)
        y = np.tile((64 + codes).astype("<u2"), (h, 1))
        u = v = np.full((h // 2, w // 2), 512, "<u2")
        ref = np.tile(srgb(bt2390(codes / 876) / 100), (h, 1))
    else:
        raise ValueError(case.scene)
    if ref.ndim == 2:
        ref = ref[:, :, None]
    return b"".join(p.tobytes() for p in (y, u, v)), ref.astype(np.float32)


def quality(ref, rgb):
    h, w, channels = rgb.shape
    if h % 8 or w % 8 or channels != 3 or ref.shape not in ((h, w, 1), rgb.shape):
        raise ValueError("Mismatched or unaligned image dimensions")
    squared, total = 0., 0.

    def mean(a):
        return a.reshape(-1, 8, w // 8, 8, a.shape[2]).mean(axis=(1, 3))

    for row in range(0, h, 128):
        x, y = (a[row:row+128].astype(np.float64) for a in (ref, rgb))
        squared += np.sum((x - y)**2)
        mx, my = mean(x), mean(y)
        vx, vy, cov = mean(x*x) - mx*mx, mean(y*y) - my*my, mean(x*y) - mx*my
        total += np.sum((2*mx*my + .01**2) * (2*cov + .03**2) /
                        ((mx*mx + my*my + .01**2) * (vx + vy + .03**2)))
    mse = squared / rgb.size
    if not math.isfinite(mse):
        raise ValueError("Non-finite image")
    return dict(psnr_db=-10 * math.log10(mse) if mse else None, ssim=total * 64 / rgb.size)


def artifact(scene, rgb, ref, linear):
    if scene == "up":
        edge = rgb[100, :, 0]
        low, high = ref[100, [0, -1], 0]
        return 100 * max(0., low - edge.min(), edge.max() - high) / (high - low)
    if scene == "down":
        return rgb[-240:-16, 16:-16, 0].std(dtype=np.float64) * 255
    if scene == "gradient":
        return 100 * np.mean(np.abs(np.diff(rgb[:, :, 0], axis=1)) * 255 > .75)
    if scene == "chroma":
        return np.sqrt(np.mean((rgb[550:] - ref[550:])**2)) * 255
    nits = bt2390(hdr_codes(rgb.shape[1]) / 876)
    return np.max(np.abs(linear * 100 - nits[None, :, None]))


def readback(case, backend, path, ref):
    w, h = case.target, case.target * 9 // 16
    raw = path.read_bytes()
    if len(raw) != w * h * 8:
        raise ValueError("Expected one RGBA16F frame")
    linear = np.frombuffer(raw, "<f2").reshape(h, w, 4)[:, :, :3].astype(np.float32)
    if not np.isfinite(linear).all():
        raise ValueError("Non-finite GPU output")
    if case.scene == "hdr" and backend == "libplacebo":
        # libplacebo linear units use PL_COLOR_SDR_WHITE (203 nits). Bulga uses 100.
        linear *= 203 / 100
    rgb = srgb(linear)
    scores = quality(ref, rgb)
    scores[ARTIFACTS[case.scene][0]] = float(artifact(case.scene, rgb, ref, linear))
    return scores, rgb, hashlib.sha256(raw).hexdigest()


def invoke(args, temp, case, backend, source):
    cmd = [str(args.binary.resolve()), backend, case.feature, str(case.source), str(case.source * 9 // 16),
           str(case.target), str(case.target * 9 // 16), str(args.warmup), str(args.frames)]
    env = dict(os.environ, VK_DRIVER_FILES=str(args.icd.resolve()))
    result = subprocess.run(cmd, input=source, cwd=temp, env=env, stdout=subprocess.PIPE, check=True, timeout=180)
    samples = {"wall_ms": [], "gpu_ms": []}
    for line in result.stdout.decode().splitlines():
        key, value = line.split(" ", 1)
        if key in ("wall_ms", "gpu_ms"):
            samples[key].append(float(value))
        else:
            samples[key] = int(value) if key in ("rss_bytes", "metal_bytes") else value
    if samples["metal_bytes"] < case.target * (case.target * 9 // 16) * 8:
        raise ValueError(f"Metal allocation count does not cover the {backend} output surface")
    for key in ("wall_ms", "gpu_ms"):
        values = samples[key]
        if len(values) != args.frames or not all(math.isfinite(x) and x > 0 for x in values):
            raise ValueError(f"Invalid {key} samples from {backend}")
    return samples


def summarize(runs):
    summary = {"peak_rss_mib": max(r["rss_bytes"] for r in runs) / 2**20,
               "metal_mib": float(np.median([r["metal_bytes"] for r in runs])) / 2**20}
    for k in ("wall_ms", "gpu_ms"):
        values = [x for r in runs for x in r[k]]
        summary[k] = float(np.median(values))
        summary[k + "_p95"] = float(np.percentile(values, 95))
    return summary


def png_url(pixels):
    def chunk(kind, data):
        payload = kind + data
        return struct.pack(">I", len(data)) + payload + struct.pack(">I", zlib.crc32(payload))

    h, w, _ = pixels.shape
    header = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    rgb = np.broadcast_to(pixels, (h, w, 3))
    rows = np.rint(np.clip(rgb, 0, 1) * 255).astype(np.uint8)
    body = zlib.compress(b"".join(b"\0" + row.tobytes() for row in rows))
    png = b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"IDAT", body) + chunk(b"IEND", b"")
    return "data:image/png;base64," + base64.b64encode(png).decode()


def preview(case, ref, rgb):
    h, w = ref.shape[:2]
    x = w - 144 if case.scene == "hdr" else w // 2

    def crop(a):
        return np.vstack([a[y-36:y+36, x-144:x+144] for y in (h//8, 7*h//8)])

    a = crop(ref)
    chart = {"Reference": png_url(a)}
    for name in BACKENDS:
        b = crop(rgb[name])
        chart[name] = png_url(b)
        chart[f"{name} error"] = png_url(32 * np.abs(a - b))
    return chart


def benchmark(args, case, temp, index):
    source, ref = fixture(case)
    runs = {k: [] for k in BACKENDS}
    orders = []
    images, scores = {}, {}
    for i in range(args.rounds):
        order = BACKENDS if (index + i) % 2 == 0 else BACKENDS[::-1]
        orders.append(order)
        for name in order:
            output = temp / "output.rgba16f"
            output.unlink(missing_ok=True)
            run = invoke(args, temp, case, name, source)
            if not i:
                scores[name], images[name], digest = readback(case, name, output, ref)
                run["output_sha256"] = digest
            else:
                run["output_sha256"] = hashlib.sha256(output.read_bytes()).hexdigest()
                if run["output_sha256"] != runs[name][0]["output_sha256"]:
                    raise ValueError(f"{case.name} {name} output changed across rounds")
            runs[name].append(run)
    if len({r["device"] for backend in runs.values() for r in backend}) != 1:
        raise ValueError("Backends did not use the same device")
    summary = {k: {**summarize(runs[k]), **scores[k]} for k in BACKENDS}
    for name, s in summary.items():
        print(case.name, name, " ".join(f"{k}={v:.6g}" if v is not None else f"{k}=inf"
                                       for k, v in s.items()), flush=True)
    row = {**asdict(case), "input_sha256": hashlib.sha256(source).hexdigest(),
           "summary": summary, "runs": runs, "order": orders}
    return row, preview(case, ref, images)


def report(data, previews):
    parts = ["""<!doctype html><html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Bulga and libplacebo renderer comparison</title>
<style>
body{font:16px/1.45 system-ui;margin:3em auto;max-width:1220px;padding:0 1em;background:#10181d;color:#ecf3f6}
h1,h2{line-height:1.15}h2{margin-top:2em}div{overflow:auto}table{width:100%;font-variant-numeric:tabular-nums;white-space:nowrap}
td,th{padding:.4em;text-align:right;border-bottom:1px solid #374450}td:first-child,th:first-child{text-align:left}
tr:nth-child(4n+2),tr:nth-child(4n+3){background:#19252d}a{color:#acdcf8}
section{display:grid;grid-template-columns:repeat(3,1fr);gap:1em}img{width:100%;image-rendering:pixelated}
figure{margin:0}figure:nth-child(3){grid-column:2}figcaption,th{color:#7fdacf}
</style><h1>Bulga and libplacebo</h1>"""]
    first = next(iter(data["cases"].values()))["runs"]["libplacebo"][0]
    parts.append(f'<p>{html.escape(first["device"])} · macOS {data["macos"]} · libplacebo {html.escape(first["version"])} · '
                 f'{data["rounds"]} rounds × {data["frames"]} frames after {data["warmup"]} warmups</p>')
    parts.append("""<p>Compare median wall time for synchronous upload through completion. GPU intervals use
Metal command times and separate Vulkan queue markers that can include idle time. RSS measures peak
process memory before readback. Metal measures live allocations. These memory counts can overlap.
PSNR and 8×8 SSIM use RGB against the analytic reference. The libplacebo EWA cases use fragment shaders.</p>
<div><table><tr><th>Workload</th><th>Renderer</th><th>Wall ms</th><th>p95 ms</th><th>GPU ms</th>
<th>RSS MiB</th><th>Metal MiB</th><th>PSNR dB</th><th>SSIM</th></tr>""")
    for case, results in data["cases"].items():
        for name, s in results["summary"].items():
            psnr = "∞" if s["psnr_db"] is None else f'{s["psnr_db"]:.2f}'
            parts.append(f'<tr><td><a href="#{case}">{case}</a></td><td>{name}</td><td>{s["wall_ms"]:.3f}</td>'
                         f'<td>{s["wall_ms_p95"]:.3f}</td><td>{s["gpu_ms"]:.3f}</td>'
                         f'<td>{s["peak_rss_mib"]:.1f}</td><td>{s["metal_mib"]:.1f}</td>'
                         f'<td>{psnr}</td><td>{s["ssim"]:.6f}</td></tr>')
    parts.append("""</table></div><p>Each preview stacks two 288 × 72 regions from the upper and lower parts of the chart.
The bottom row shows absolute sRGB errors amplified 32×. Smaller artifact values are better.</p>""")
    for case, chart in previews.items():
        row = data["cases"][case]
        parts.append(f'<h2 id="{case}">{case} · {row["source"]} → {row["target"]} pixels wide</h2>')
        metric, label = ARTIFACTS[row["scene"]]
        parts.append(f'<p>{label} &nbsp; ' + " · ".join(
            f"{k} {s[metric]:.5g}" for k, s in row["summary"].items()) + "</p><section>")
        for title, url in chart.items():
            parts.append(f'<figure><figcaption>{title}</figcaption><img src="{url}" alt="{case} {title}"></figure>')
        parts.append("</section>")
    return "\n".join(parts) + "\n</html>\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=Path("build/release/renderer_comparison"))
    parser.add_argument("--output", type=Path, default=Path("build/renderer-comparison"))
    parser.add_argument("--icd", type=Path, default=Path("/opt/homebrew/etc/vulkan/icd.d/MoltenVK_icd.json"))
    parser.add_argument("--warmup", type=int, default=8)
    parser.add_argument("--frames", type=int, default=30)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--case", action="append", choices=[c.name for c in CASES])
    args = parser.parse_args()
    if not all(1 <= n <= 10000 for n in (args.warmup, args.frames, args.rounds)):
        parser.error("Counts must be in 1..10000")
    if not args.binary.is_file() or not args.icd.is_file():
        parser.error("Missing comparison probe or Vulkan ICD.")
    data = dict(warmup=args.warmup, frames=args.frames, rounds=args.rounds,
                macos=platform.mac_ver()[0], numpy=np.__version__, icd=args.icd.name,
                binary_sha256=hashlib.sha256(args.binary.read_bytes()).hexdigest(), cases={})
    previews = {}
    args.output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as tmp:
        for i, case in enumerate(CASES):
            if not args.case or case.name in args.case:
                data["cases"][case.name], previews[case.name] = benchmark(args, case, Path(tmp), i)
    (args.output / "results.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
    (args.output / "index.html").write_text(report(data, previews))
    print(args.output / "index.html")


if __name__ == "__main__":
    main()
