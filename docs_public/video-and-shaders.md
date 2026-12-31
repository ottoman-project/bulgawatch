# Video pipeline, HDR, LUTs, and custom shaders

Every video frame in BulgaWatch passes through a GPU pipeline written in Yugo
(`src/shaders/video.yugo`). Yugo compiles the same shader source to **Metal** on
macOS and **SPIR-V (Vulkan)** on Linux, so both platforms share the same color
math, scaling filters, HDR tone mapping, LUT grading, and custom shader hooks.

---

## Why the pipeline works in linear light

Video files store pixels in compressed, gamma-encoded YUV (usually 8-bit or
10-bit). If you resize, blur, or blend subtitles directly on gamma-encoded
values, dark edges and highlights shift in brightness and tint.

BulgaWatch instead unpacks every frame into **16-bit floating-point linear RGB
(`RGBA16F`)**—where `1.0` equals 100 nits of light—performs scaling, tone
mapping, custom effects, LUT grading, and subtitle/OSD compositing in linear
light, and only encodes back to display sRGB (or native HDR) at the very end.

---

## Step-by-step GPU pipeline

Here is the journey of a single frame from decoder output to screen:

```text
Decoded YUV frame (8 / 9 / 10 / 12 / 14 / 16-bit, or HW biplanar surface)
  │
  ▼  1. Unpack, chroma upsampling & optional debanding
        • Bilinear or bicubic chroma reconstruction (respecting chroma location)
        • Optional GPU debanding (--deband) before color conversion
  │
  ▼  2. YUV → Linear RGB + color-space conversion
        • Expands limited/full range, applies BT.601 / BT.709 / SMPTE 240M / BT.2020 matrix
        • Decodes transfer curve (SDR curves, PQ, or HLG) and converts primaries
  │
  ▼  3. Optional HDR brightness measurement (when --hdr-adaptive yes)
        • GPU pyramid measures scene peak & average luminance before scaling
        • Optional percentile histogram (--hdr-percentile) avoids single-pixel spikes
  │
  ▼  4. Pre-scale custom shader hooks (--shader ... with --stage pre-scale)
  │
  ▼  5. Scaling to display size
        • bilinear, lanczos3, or ewa-lanczossharp
        • Optional staged downscaling, anti-ringing, and sigmoidal light scaling
  │
  ▼  6. Post-scale custom shader hooks (--stage post-scale)
  │
  ▼  7. Tone mapping & gamut compression (for HDR on SDR screens, or wide gamut)
  │
  ▼  8. Display custom shader hooks (--stage display) + 3D .cube LUT grading (--lut)
  │
  ▼  9. Subtitles (libass) & on-screen controls composited at crisp display resolution
  │
  ▼ 10. Final output pass
        • Encodes sRGB + dithering (ordered, blue-noise, or none) for 8-bit output
        • Or outputs 16-bit linear / native HDR directly
```

When you pause the video and move the mouse over the timeline, BulgaWatch
**caches** the processed video frame and only re-runs steps 9–10 for the
controls and subtitles—so paused UI redraws stay fast and quiet.

---

## Tuning video quality

### Quick preset

If you don't want to tune individual knobs, pass one flag:

```sh
bulgawatch --render-quality quality movie.mkv
```

`--render-quality quality` turns on a balanced high-quality bundle (any
individual flag you also pass overrides its piece of the preset):

- `--scale lanczos3`
- `--antiring 0.5`
- `--downscale staged`
- `--deband yes`
- `--dither blue-noise`
- `--gamut compress`

### Scaling options

| Option | Values | Plain-English meaning |
| --- | --- | --- |
| `--scale` | `bilinear` *(default)*, `lanczos3`, `ewa-lanczossharp` | `bilinear` is fastest; `lanczos3` is crisp separable scaling; `ewa-lanczossharp` is a 2D circular Jinc filter that gives very clean diagonal edges when upscaling. |
| `--downscale` | `direct` *(default)*, `staged` | `staged` halves large resolutions in area-averaged steps first so shrinking 4K→720p doesn't shimmer or alias. |
| `--antiring` | `0`..`1` | Suppresses bright/dark halos around sharp edges caused by negative filter lobes (e.g. `0.5`). |
| `--chroma` | `bilinear` *(default)*, `bicubic` | How subsampled color planes (like 4:2:0) are upscaled to match luma. |
| `--sigmoid` | `no` *(default)*, `yes` | Scales in a sigmoidal light curve to further reduce dark/bright ringing on high-contrast edges. |

### Debanding and dithering

- **Debanding (`--deband yes`, or press `D` while playing):** Smooths out
  stair-stepped color bands in dark skies or fog from 8-bit compressed video.
  Tune with `--deband-strength 0..100`, `--deband-radius 1..64`, and
  `--deband-grain 0..100`.
- **Dithering (`--dither ordered|blue-noise|none`):** Prevents banding when
  converting high-precision linear light down to an 8-bit screen. `ordered` is
  the default; `blue-noise` spreads quantization noise more naturally; `none`
  rounds directly. (16-bit output disables dithering.)

### HDR playback

BulgaWatch supports both **PQ (HDR10)** and **HLG** video:

| Flag | What it does |
| --- | --- |
| `--hdr auto` | Plays SDR normally and automatically tone-maps HDR videos for your SDR screen (this is the default on Linux). |
| `--hdr tone-map` | Tone-maps HDR content down to SDR. |
| `--hdr native` | Sends 16-bit HDR straight to an HDR-capable display (macOS EDR / Vulkan HDR swapchain). Cannot be combined with SDR LUTs or SDR gamut compression. |
| `--hdr reject` | Rejects HDR streams instead of tone-mapping (macOS default unless you pass `--hdr auto`, `tone-map`, or `native`). |

When tone-mapping HDR to SDR, you can refine the look with:

- `--tone-map bt2390|reinhard|linear|clip` — chooses the highlight roll-off curve (`bt2390` is the default).
- `--hdr-adaptive yes` — measures each frame's brightness on the GPU and smoothly adapts tone mapping scene by scene (with automatic scene-cut detection). Add `--hdr-percentile 99.5` (range `1..100`) to ignore tiny outlier specular pixels.
- `--hdr-peak NITS` — manually specify the source peak brightness (`100..10000`, cannot be combined with `--hdr-adaptive yes`).
- `--gamut compress` — smoothly pulls wide-gamut (BT.2020 / P3) colors inside your display's color space instead of hard-clipping them.

---

## Color grading with 3D `.cube` LUTs

BulgaWatch natively parses and applies standard Adobe `.cube` 3D lookup tables
(sizes 2³ up to 65³) using tetrahedral interpolation on the GPU.

Try the bundled warm look in [`examples/luts/warm.cube`](../examples/luts/warm.cube):

```sh
bulgawatch --lut examples/luts/warm.cube --lut-strength 0.6 movie.mkv
```

- `--lut-strength 0..1` blends between the original picture (`0`) and the full
  LUT (`1`, default).
- `--lut-space srgb|linear` tells BulgaWatch whether the `.cube` file expects
  display sRGB values (most creative LUTs, default) or linear BT.709 light.
- While playing, press **`L`** to toggle the LUT on/off, and **`,` / `.`** to
  dial the strength down or up in 5% steps.

---

## Writing custom GPU shaders in Yugo

You can write your own real-time video effects in Yugo, compile them into
`.bulgashader` packages **without rebuilding BulgaWatch**, and load up to **8**
effects in a chain.

### 1. Write a shader hook

A basic fragment hook is just one Yugo function. Here is
[`examples/shaders/exposure.yugo`](../examples/shaders/exposure.yugo):

```yugo
func hook(_ image: gpu.TextureRead<gpu.Rgba16Float>, _ uv: simd.Vector<f32, 2>,
          _ p: HookParameters) -> simd.Vector<f32, 4> {
    let value = image.sample(gpu.LinearClampToEdge(), at: uv)
    return [value[0] * p.p0, value[1] * p.p0, value[2] * p.p0, 1.0]
}
```

`HookParameters` gives your shader four user floats (`p.p0`, `p.p1`, `p.p2`,
`p.p3`), the video timestamp (`p.time`), and the frame counter (`p.frame`).

Check the other examples in `examples/shaders/`:

- [`identity.yugo`](../examples/shaders/identity.yugo) — minimal passthrough template
- [`exposure.yugo`](../examples/shaders/exposure.yugo) — linear brightness gain (`p0`)
- [`sharpen.yugo`](../examples/shaders/sharpen.yugo) — unsharp mask with strength (`p0`) and anti-ringing clamp (`p1`)
- [`source_mix.yugo`](../examples/shaders/source_mix.yugo) — blends the current image with an auxiliary texture (`--aux source` or `--aux stage`)
- [`compute_exposure.yugo`](../examples/shaders/compute_exposure.yugo) — per-pixel GPU compute kernel (`--compute`)

### 2. Compile the shader package

Use [`scripts/compile_shader.py`](../scripts/compile_shader.py) with your `yugoc`
compiler:

```sh
# Compile for the current platform (Metal on macOS, Vulkan SPIR-V on Linux)
python3 scripts/compile_shader.py \
  --compiler /path/to/yugoc \
  --input examples/shaders/sharpen.yugo \
  --output build/sharpen.bulgashader
```

Useful `compile_shader.py` options:

- `--stage pre-scale|post-scale|display` — chooses where in the pipeline your
  effect runs (`display` is the default).
- `--aux source|stage` — gives a fragment hook a second read-only texture:
  either the original linear video (`source`) or the image entering the current
  stage (`stage`).
- `--compute` — compiles a per-pixel compute kernel instead of a fragment
  shader.
- `--target metal|vulkan` — cross-compile a package for macOS or Linux.

### 3. Run and live-reload it in BulgaWatch

Pass one or more `--shader` packages, with optional `--shader-params a,b,c,d`
after each one:

```sh
bulgawatch \
  --shader build/sharpen.bulgashader --shader-params 0.6,0.8,0,0 \
  movie.mkv
```

While watching:

- Press **`H`** to bypass or re-enable the shader chain.
- Re-run `compile_shader.py` after editing your `.yugo` file, then press
  **`Shift+H`** in BulgaWatch to hot-reload the updated shader on the fly
  without interrupting playback.

---

## Linux GPU selection and CPU fallback

On Linux, BulgaWatch automatically picks a Vulkan GPU. You can override this
with the `BULGAWATCH_GPU` environment variable:

- `BULGAWATCH_GPU="Radeon"` — pick a GPU whose Vulkan device name matches
- `BULGAWATCH_GPU=cpu` — bypass Vulkan and render on the CPU using BulgaWatch's
  built-in multithreaded CPU scaler (disables GPU shaders, LUTs, and advanced
  GPU effects, which is handy for headless testing or systems without Vulkan)
