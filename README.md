# BulgaWatch

<img align="right" src="./assets/bulgawatch.png" alt="BulgaWatch logo — a circular play button in white, green, and red" width="200"/>

BulgaWatch is a desktop media player for **macOS (Apple Silicon)** and **x86-64 Linux**, written in [Yugo](https://serjective.org/yugo).

It plays local videos, audio files, folders, and still images using a GPU video pipeline (Metal on macOS, Vulkan on Linux), hardware video decoding where available, and a built-in suite of Yugo media decoders and container readers. You can build it with FFmpeg or librempeg for broad format fallback, or build it completely standalone with no FFmpeg dependency at all.

## What it includes

- **Built-in decoding plus optional FFmpeg/librempeg fallback.** Uses hardware decoding first (VideoToolbox on macOS, Vulkan Video on Linux), then falls back to BulgaWatch's own Yugo software decoders for common video, audio, image, and container formats—and optionally to FFmpeg or librempeg if enabled at build time.
- **High-quality GPU video rendering.** Unpacks 8- to 16-bit video into linear light on the GPU, with selectable scaling (`bilinear`, `lanczos3`, `ewa-lanczossharp`), debanding, ordered or blue-noise dithering, HDR native output or adaptive tone mapping, 3D `.cube` LUT color grading, and loadable custom Yugo shaders.
- **Audio and subtitles.** Plays stereo, 5.1, or 7.1 audio with 0.1×–10× playback speed and optional pitch correction, live audio/subtitle track switching, automatic language matching, and ASS/SSA/SRT/WebVTT/MOV_TEXT subtitle rendering via `libass`.
- **Everyday player controls.** On-screen timeline and controls with live scrubbing, playlists and folder playback, automatic resume, A–B looping, single-frame stepping, screenshots, system media keys, and a simple `config.txt` file for saving your defaults.

## Build and try it

Install Yugo and the system libraries using the
[installation guide](docs_public/installation.md). The default build uses the
invoking `yugoc`. For a reproducible build, use the [tested Yugo revision](yugo-revision)
and optionally [pin a local snapshot](docs_public/installation.md#pin-a-local-yugo-toolchain-snapshot).

```sh
# Standalone build with the built-in decoders
yugoc build --release --frozen --option media-backend=none

# Default backend with Homebrew or system FFmpeg (omit the opt-in for LGPL builds)
yugoc build --release --frozen --option enable-gpl=true
```

Play a video, inspect its tracks, or try the higher-quality video preset:

```sh
build/release/bulgawatch movie.mkv
build/release/bulgawatch --list-tracks movie.mkv
build/release/bulgawatch --render-quality quality --hdr auto movie.mkv
```

Run `build/release/bulgawatch --help` to see all options and keyboard shortcuts.

## Documentation

- [Installation guide](docs_public/installation.md) — building Yugo and BulgaWatch on macOS and Linux, choosing a media backend, and running tests
- [Everyday usage](docs_public/usage.md) — keyboard and mouse controls, subtitles, audio tracks, playlists, and `config.txt`
- [How BulgaWatch works](docs_public/how-it-works.md) — a plain-English tour of the player's threads, sync, decoding engines, built-in codecs, and platform bridges
- [Video pipeline, HDR, LUTs, and custom shaders](docs_public/video-and-shaders.md) — how frames go from YUV to your screen, plus how to apply `.cube` LUTs and write your own Yugo GPU effects

## License

BulgaWatch's original source code is dual-licensed under your choice of:

- [MIT License](LICENSE-MIT)
- [Apache License, Version 2.0](LICENSE-APACHE)

See [LICENSE](LICENSE) and the notices in [licenses/](licenses/) for third-party terms. When built with FFmpeg, librempeg, or other linked libraries, those libraries keep their own licenses; the build writes a `media-license.txt` report describing the linked media backend.
