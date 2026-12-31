# How BulgaWatch works

This is a plain-English overview of how BulgaWatch is structured, how a file on
disk becomes synchronized video and sound on your screen, and how its built-in
decoders and native platform bridges fit together.

---

## The big picture

```text
                       ┌──────────────────────┐
                       │     Media file       │
                       └────┬──────┬──────┬───┘
                            │      │      │
              ┌─────────────▼─┐  ┌─▼──────────┐  ┌─▼────────────────┐
              │ Video worker  │  │Audio worker│  │ Subtitle loader  │
              │ (HW or SW     │  │(decode,    │  │ (async,          │
              │  decode)      │  │ resample,  │  │  cancellable)    │
              └───────┬───────┘  │ speed/pitch│  └────────┬─────────┘
                      │          └─────┬──────┘           │
            bounded frame queue        │ lock-free        │ batched ASS
            (up to 8 frames /          │ ring buffer      │ events
             64 MiB)                   │                  │
                      ▼                ▼                  ▼
              ┌──────────────────────────────────────────────────┐
              │                   UI / Window thread             │
              │  • Matches video PTS against the audio clock     │
              │  • Runs libass + OSD layout                      │
              │  • Submits Yugo GPU shaders (Metal or Vulkan)    │
              └────────────────────────┬─────────────────────────┘
                                       ▼
                 Display (Metal / Vulkan)  +  Speakers (CoreAudio / ALSA)
```

### Clean split between Yugo and native code

BulgaWatch puts almost all of its logic in **Yugo**:

- **Yugo owns** playback state, A/V timing, thread lifecycle, memory ownership,
  container parsers, software video/audio/image decoders, audio speed/pitch DSP,
  CPU scaling, subtitle timing, on-screen controls, configuration, and all GPU
  shaders.
- **Thin C / Objective-C bridges (`native/`)** talk to operating-system APIs
  that have no direct Yugo interface:
  - **macOS:** AppKit window & menus, Metal submission, CoreAudio output,
    VideoToolbox hardware decode, and Now Playing media keys.
  - **Linux:** Wayland windowing (`libdecor`, fractional scaling, idle
    inhibition), Vulkan rendering & Vulkan Video decode, ALSA audio output, and
    MPRIS media keys via `libsystemd`.

---

## Threads, responsiveness, and seeking

A common bug in media players is freezing the window while opening a slow file,
loading large subtitles, or scrubbing rapidly. BulgaWatch avoids this by keeping
slow work off the UI thread:

1. **Instant window startup.** The window opens first and stays responsive to
   resize, fullscreen, pause, and quit while media files and subtitles load in
   the background.
2. **Video worker.** Decodes frames ahead of time into a bounded queue (at most
   **8 frames** and **64 MiB** of pixel data). When the queue is full—for
   example while paused—the worker simply waits instead of eating unbounded RAM.
3. **Audio worker + lock-free ring buffer.** Decodes audio, converts channels
   and sample rate, applies speed/pitch processing, and writes ready-to-play
   float samples into a preallocated ring buffer. The OS audio callback only
   reads from that ring buffer—it never allocates memory or takes a mutex, which
   keeps audio glitch-free.
4. **Cancellable subtitle loader.** Reads embedded or sidecar text subtitles on
   a worker thread and hands them to `libass` on the UI thread in small batches
   so even huge subtitle tracks don't stall startup.

### How rapid seeking stays clean ("generations")

Every time you seek (or switch tracks / change speed), BulgaWatch increments a
**generation number**. Any frame, audio chunk, or in-flight read tagged with an
older generation is immediately discarded. If you drag the timeline across a
movie, the workers cancel stale reads cleanly and jump straight to your latest
target instead of queuing up a backlog of old seeks.

---

## Keeping audio and video in sync

- **Audio is the master clock.** The audio output device reports how many
  samples have actually played (accounting for device and driver latency). The
  UI thread asks: *"What media timestamp is leaving the speakers right now?"*
  and shows the matching video frame.
- **Late-frame handling.** If decoding falls temporarily behind, late video
  frames are skipped so playback catches up instead of drifting out of sync.
- **Fallback clock.** For `--video-only` files, or when an audio track ends
  before the video does, BulgaWatch seamlessly switches to a monotonic system
  clock scaled by the current playback speed.
- **Speed and pitch processing (0.1×–10×).** Implemented directly in Yugo
  (`src/playback/audio_rate.yugo`):
  - With **pitch correction on** (the default), BulgaWatch uses a stereo
    **WSOLA** (waveform-similarity overlap-add) time-stretcher so voices stay at
    their natural pitch.
  - With **pitch correction off** (`P` or `--pitch-correction no`), it uses a
    windowed-sinc resampler that speeds up or slows down pitch like tape.
  - At 1.0×, both are bypassed so samples pass through untouched.

---

## How decoding engines work (`--media-engine` and `--hwdec`)

BulgaWatch can decode media in three ways:

1. **Hardware video decoding** — VideoToolbox on macOS (H.264, HEVC) and Vulkan
   Video on Linux (H.264, HEVC, VP9). Decoded surfaces can be handed straight to
   the GPU renderer without extra pixel copies on the CPU. If the hardware
   decoder hits an unsupported profile or an error mid-stream, BulgaWatch
   automatically falls back to software decoding from the same point.
2. **BulgaWatch's native Yugo decoders** — Built right into the player with no
   external codec library required.
3. **External media provider (FFmpeg or librempeg)** — Optional fallback when
   built with `--option media-backend=ffmpeg` (default) or `librempeg`.

You control the choice with two flags:

- `--media-engine auto` *(default)* — Tries hardware decoding first; then on
  Apple Silicon (`arm64`) prefers BulgaWatch's own Yugo software decoders before
  falling back to FFmpeg/librempeg. On x86-64 Linux (when a provider is built
  in), it tries hardware decoding first and otherwise uses the provider unless
  you select `native`.
- `--media-engine native` — Uses only hardware decoding and BulgaWatch's own
  Yugo decoders (no FFmpeg/librempeg).
- `--media-engine provider` — Uses FFmpeg/librempeg directly (only available
  when built with a media backend).
- `--hwdec auto|on|off` — Controls hardware video decoding (`off` forces
  software decoding).

When built with `--option media-backend=none`, BulgaWatch runs purely on
hardware decoding + its own Yugo decoders, containers, audio mixer/resampler,
and subtitle parsers.

---

## Built-in codecs, containers, and images

BulgaWatch includes its own Yugo implementations of:

| Category | Built-in support |
| --- | --- |
| **Video codecs** | H.264 (AVC), H.265 (HEVC), H.266 (VVC), AV1, VP9, VP8, MPEG-2, MJPEG |
| **Audio codecs** | AAC (LC), MP3, MP1/MP2, Opus, Vorbis, FLAC, ALAC, AC-3 / E-AC-3, linear PCM |
| **Still images** | PNG, JPEG, WebP (with EXIF orientation handling) |
| **Containers & bitstreams** | MP4 / MOV (ISOBMFF), Matroska / WebM, MPEG-TS, MPEG-PS, Ogg, AVI, WAV, FLAC, raw MP3, IVF, OBU, Annex-B |
| **Subtitles** | External ASS, SSA, SRT; embedded Matroska ASS/SSA/SRT and MP4 `tx3g` timed text (plus WebVTT/MOV_TEXT via provider), rasterized with `libass` |

### Resilience to imperfect files

Real-world media files sometimes have damaged packets, missing keyframe indices
(like MPEG transport streams), or mid-stream audio format changes (such as a
broadcast switching from stereo to 5.1). BulgaWatch's decoders skip damaged
packets instead of crashing on the first bad frame, search backward cleanly for
keyframes in unindexed streams, and rebuild the audio conversion pipeline
automatically if the channel count or sample rate changes mid-file.

### Fast SIMD kernels and formal proofs

The performance-critical inner loops of the native decoders and CPU scaler
(transforms, motion interpolation, deblocking, CABAC entropy decoding, pixel
packing) include hand-written ARM64 and x86-64 assembly kernels alongside
portable Yugo reference versions (`--option portable-kernels=true` switches
everything to the portable versions).

As an extra reliability measure, the H.264 CABAC entropy reader—both its core
ARM64 assembly kernels and the surrounding Yugo engine—has machine-checked
correctness proofs in HOL4 against the H.264 standard. See
[`proofs/cabac/README.md`](../proofs/cabac/README.md) if you're curious about
the formal verification work.

---

Next: learn how decoded frames are color-converted, scaled, tone-mapped, and
shaded on the GPU in [Video pipeline, HDR, LUTs, and custom shaders](video-and-shaders.md).
