# Installing and building BulgaWatch

**Human Note**: These instructions are human-followable, but it might be easier and faster to ask an AI coding agent to compile and install BulgaWatch for you.

BulgaWatch is written in [Yugo](https://serjective.org/yugo), so building it has
two steps:

1. **Build or install the Yugo compiler (`yugoc`)** using CMake.
2. **Build BulgaWatch** using `yugoc build --release`.

BulgaWatch supports **macOS (Apple Silicon)** and **x86-64 Linux**.

---

## Choose a media backend

Before building, decide which media backend you want. You can switch at any time
by passing `--option media-backend=...` to `yugoc build`:

| Backend option | What it does | Extra media libraries needed |
| --- | --- | --- |
| `ffmpeg` *(default)* | Uses hardware decoding and BulgaWatch's own decoders, with FFmpeg as a fallback for formats BulgaWatch doesn't decode natively. | FFmpeg (`libavformat`, `libavcodec`, `libavfilter`, `libavutil`) |
| `none` *(standalone)* | Uses only hardware decoding and BulgaWatch's built-in Yugo decoders, containers, audio resampler, and subtitle parsers. | None (still needs `libass` for subtitles, plus `libpng` on Linux for screenshots) |
| `librempeg` | Same fallback setup as `ffmpeg`, using a local [librempeg](https://github.com/librempeg/librempeg) build. | Local librempeg build + `--option enable-gpl=true` |

> **License check note:** By default, the build checks the license of the linked
> FFmpeg libraries and rejects GPL builds unless you explicitly opt in with
> `--option enable-gpl=true`. Standard Homebrew and Linux distro FFmpeg packages
> usually include GPL components, so either pass `--option enable-gpl=true`,
> build an LGPL-only FFmpeg with `scripts/build_backend.py`, or build standalone
> with `--option media-backend=none`.

---

## macOS (Apple Silicon)

Building Yugo and BulgaWatch on macOS requires **macOS 26 or newer on Apple
Silicon**, with Xcode 26 or newer (or matching Command Line Tools).

### 1. Get the sources

Adjust the paths below to match where you keep source checkouts:

```sh
YUGO_SOURCE="$HOME/src/yugolang"
BULGA_SOURCE="$HOME/src/bulga"
```

Clone Yugo if you don't already have it:

```sh
mkdir -p "$HOME/src"
git clone https://github.com/serjective/yugo.git "$YUGO_SOURCE"
git -C "$YUGO_SOURCE" checkout --detach "$(cat "$BULGA_SOURCE/yugo-revision")"
```

The last command selects the [tested Yugo commit](../yugo-revision) in the new
clone. If you already use a compatible compiler you can skip the compiler build.

### 2. Install Xcode tools and Homebrew packages

Install Apple's command-line tools if needed:

```sh
xcode-select --install
```

Install [Homebrew](https://brew.sh/), then install the required tools and
libraries. Yugo requires **LLVM and Clang 22.x**, so install the versioned
`llvm@22` and `lld@22` formulas:

```sh
brew install cmake ninja llvm@22 lld@22 python libass
```

If you want the default FFmpeg backend (rather than `--option media-backend=none`),
also install FFmpeg:

```sh
brew install ffmpeg
```

Put LLVM 22 and LLD 22 on your `PATH` for this shell:

```sh
YUGO_LLVM_PREFIX="$(brew --prefix llvm@22)"
YUGO_LLD_PREFIX="$(brew --prefix lld@22)"
export PATH="$YUGO_LLVM_PREFIX/bin:$YUGO_LLD_PREFIX/bin:$(brew --prefix)/bin:$PATH"
```

Keep this terminal open for the next steps (or re-run those exports in a new
shell).

### 3. Build Yugo

Configure and build Yugo's native Release toolchain (`yugoc`, `yugo-bindgen`,
standard library, and runtime):

```sh
cd "$YUGO_SOURCE"
cmake --preset release \
  -DYUGO_BUILD_TESTS=OFF \
  -DCMAKE_OSX_DEPLOYMENT_TARGET=26.0 \
  -DLLVM_DIR="$YUGO_LLVM_PREFIX/lib/cmake/llvm" \
  -DClang_DIR="$YUGO_LLVM_PREFIX/lib/cmake/clang" \
  -DYUGO_ELF_LINKER="$YUGO_LLD_PREFIX/bin/ld.lld"
cmake --build --preset release --parallel 2

YUGOC="$YUGO_SOURCE/build/release/yugoc"
"$YUGOC" --version
```

Two build jobs (`--parallel 2`) keep RAM usage modest. Disabling Yugo's own
tests avoids downloading Catch2 and still lets you run the BulgaWatch tests.

*(Optional)* Install Yugo into `~/.local/yugo` so `yugoc` is always available:

```sh
cmake --install "$YUGO_SOURCE/build/release" --prefix "$HOME/.local/yugo"
export PATH="$HOME/.local/yugo/bin:$PATH"
```

Keep `bin/` and `lib/` together—`yugoc` relies on its sibling standard library,
runtime, build API, and `yugo-bindgen`.

### 4. Build BulgaWatch

Return to the BulgaWatch directory:

```sh
cd "$BULGA_SOURCE"
```

BulgaWatch's macOS build script looks for Clang at `/opt/homebrew/opt/llvm/bin/clang`
by default, so pass `--option clang="$YUGO_LLVM_PREFIX/bin/clang"` when using
`llvm@22`.

**With Homebrew FFmpeg** (Homebrew's FFmpeg includes GPL codecs, so pass
`enable-gpl=true`):

```sh
"$YUGOC" build --release \
  --option clang="$YUGO_LLVM_PREFIX/bin/clang" \
  --option enable-gpl=true
```

**Standalone (no FFmpeg needed):**

```sh
"$YUGOC" build --release \
  --option clang="$YUGO_LLVM_PREFIX/bin/clang" \
  --option media-backend=none
```

The player binary is written to `build/release/bulgawatch`.

To install the binary and license files into a prefix you own (for example
`~/.local`):

```sh
"$YUGOC" install --release --prefix "$HOME/.local" \
  --option clang="$YUGO_LLVM_PREFIX/bin/clang" \
  --option enable-gpl=true
```

*(Pass `--option media-backend=none` instead of `--option enable-gpl=true` if
installing the standalone build.)*

### 5. Package a standalone release

Run these commands with the [pinned compiler](#pin-a-local-yugo-toolchain-snapshot)
to test the player and archive its install tree, including the license report
and third-party notices.

```sh
"$YUGOC" test --release --frozen --option media-backend=none
"$YUGOC" package --release --frozen --option media-backend=none \
  --output build/bulgawatch-macos-arm64.tar
(cd build && shasum -a 256 bulgawatch-macos-arm64.tar > bulgawatch-macos-arm64.tar.sha256)
```

The archive contains a command-line player. It still loads Homebrew's
`libass` at runtime. On another Apple Silicon Mac, install `libass` with
`brew install libass`, extract the archive, and run `bin/bulgawatch --help`.

---

## Linux (x86-64)

On x86-64 Linux, BulgaWatch runs natively on **Wayland** with **Vulkan**
rendering (and Vulkan Video hardware decoding when supported by your GPU
driver), **ALSA** audio, and **MPRIS** media-key support via `libsystemd`. If
Vulkan isn't available—or if you set `BULGAWATCH_GPU=cpu`—it can fall back to
CPU rendering.

### 1. Build and install Yugo

Follow Yugo's [Linux build guide](https://github.com/serjective/yugo/blob/master/docs_public/building.md)
at the [tested revision](../yugo-revision) and put `yugoc` on your `PATH`.
For the examples below that use `"$YUGOC"`, set `YUGOC="$(command -v yugoc)"`.

### 2. Install host dependencies

BulgaWatch needs:

- A C compiler (`clang` / Clang 22 for C bindings, `gcc` or `clang` for native code)
- Python 3 and `pkg-config`
- Wayland client, cursor, `wayland-protocols`, `wayland-scanner`, `libxkbcommon`, and `libdecor`
- Vulkan loader & headers (**Vulkan 1.4.317 or newer**)
- SPIRV-Tools (`spirv-opt` and `spirv-val`) to split and validate the video shaders
- `libass`, ALSA (`alsa`), and `libsystemd`
- Either **FFmpeg** development libraries (`libavformat`, `libavcodec`, `libavfilter`, `libavutil`) for the default backend, or **`libpng`** for the standalone (`media-backend=none`) backend

#### Fedora

```sh
sudo dnf install clang gcc python3 pkgconf-pkg-config \
  wayland-devel wayland-protocols-devel libxkbcommon-devel libdecor-devel \
  vulkan-loader-devel vulkan-headers spirv-tools alsa-lib-devel systemd-devel libass-devel \
  libpng-devel
```

For the default FFmpeg backend on Fedora (requires RPM Fusion or equivalent for
full FFmpeg):

```sh
sudo dnf install ffmpeg-devel
```

#### Debian and Ubuntu

```sh
sudo apt install clang gcc python3 pkg-config \
  libwayland-dev wayland-protocols libxkbcommon-dev libdecor-0-dev \
  libvulkan-dev spirv-tools libasound2-dev libsystemd-dev libass-dev libpng-dev
```

For the default FFmpeg backend:

```sh
sudo apt install libavformat-dev libavcodec-dev libavfilter-dev libavutil-dev
```

> **Vulkan version note:** `build.yugo` asks `pkg-config` for `vulkan >= 1.4.317`
> (for Vulkan Video headers). If your distro ships an older `vulkan-headers`
> package, install a newer Vulkan SDK or updated `vulkan-headers` package and
> point `PKG_CONFIG_PATH` to it.

### 3. Build BulgaWatch

From the BulgaWatch directory:

**With system FFmpeg** (most distro FFmpeg packages are GPL-enabled, so pass
`--option enable-gpl=true`):

```sh
yugoc build --release --option enable-gpl=true
```

**Standalone (no FFmpeg needed):**

```sh
yugoc build --release --option media-backend=none
```

If `yugoc` doesn't pick up Clang 22 automatically, pass it explicitly:

```sh
yugoc build --release --option clang=/usr/bin/clang-22 --option enable-gpl=true
```

If your `wayland-protocols` XML files live somewhere other than
`/usr/share/wayland-protocols`, pass `--option wayland-protocols=/your/path`.

The built executable is `build/release/bulgawatch`.

---

## Optional build setups

### Build your own LGPL FFmpeg or librempeg out of tree

If you want a clean LGPL-only FFmpeg build—or want to build against
**librempeg**—use the included helper script
[`scripts/build_backend.py`](../scripts/build_backend.py). It builds out of tree
without modifying the upstream checkout:

```sh
# Clean LGPL-only FFmpeg build
python3 scripts/build_backend.py \
  --source /path/to/ffmpeg \
  --build build/ffmpeg-lgpl \
  --provider ffmpeg \
  --enable-lgpl

# Build BulgaWatch against it (macOS)
"$YUGOC" build --release \
  --option clang="$YUGO_LLVM_PREFIX/bin/clang" \
  --option media-root="$PWD/build/ffmpeg-lgpl/install"
```

For **librempeg**:

```sh
python3 scripts/build_backend.py \
  --source /path/to/librempeg \
  --build build/librempeg \
  --provider librempeg \
  --enable-gpl

# Build BulgaWatch against it (macOS)
"$YUGOC" build --release \
  --option clang="$YUGO_LLVM_PREFIX/bin/clang" \
  --option media-backend=librempeg \
  --option enable-gpl=true \
  --option media-root="$PWD/build/librempeg/install"
```

On Linux, point `PKG_CONFIG_PATH="$PWD/build/ffmpeg-lgpl/install/lib/pkgconfig:$PKG_CONFIG_PATH"`
(or the librempeg install path) when running `yugoc build`.

### Pin a local Yugo toolchain snapshot

By default, `toolchain-mode=live` uses the invoking compiler and its matching
runtime, standard library, and binding generator. To keep compiler development
separate from BulgaWatch builds, start with a Release build of Yugo at the
[tested revision](../yugo-revision). From the BulgaWatch directory, run

```sh
python3 scripts/snapshot_toolchain.py --source "$YUGO_SOURCE" \
  --output build/toolchain --configure-local
YUGOC="$PWD/build/toolchain/bin/yugoc"
"$YUGOC" build --release --frozen --option media-backend=none
"$YUGOC" test --release --frozen --option media-backend=none
```

The helper copies the compiler, build API, libraries, and binding generator.
It writes a manifest of file hashes and selects the snapshot in the ignored
`yugo.local.toml`. Using the snapshot's own `yugoc` also pins the build planner.
The project uses the selected tools for the player, bindings, shaders, and tests.

If you already have `yugo.local.toml`, omit `--configure-local` and merge these
settings into it. Replace the placeholder with the helper's `snapshot_sha256`.
This hash covers `snapshot.json`, which includes the local source path.

```toml
[toolchain.bulgawatch]
path = "build/toolchain"
snapshot-sha256 = "<snapshot_sha256>"

[options]
toolchain-mode = "snapshot"
```

Use a new output directory for each update and change the path and hash together.
To use another compiler for one build, invoke that compiler with
`--option toolchain-mode=live`. Snapshot mode fails if the snapshot is missing
or its files fail verification.

### Portable (no assembly) codec kernels

On ARM64 and x86-64, BulgaWatch's native decoders and CPU scaler use hand-tuned
SIMD assembly kernels by default. To build using only portable Yugo reference
implementations (for debugging or comparison), add:

```sh
--option portable-kernels=true
```

---

## Try it out

```sh
# Show all CLI flags and keyboard controls
build/release/bulgawatch --help

# Play a video or audio file
build/release/bulgawatch movie.mkv

# Play a whole folder of videos
build/release/bulgawatch ~/Videos/Season1/

# Inspect tracks before playing
build/release/bulgawatch --list-tracks movie.mkv
```

On Linux, you can pick a specific Vulkan GPU by name with `BULGAWATCH_GPU="Name"`,
or force CPU rendering with `BULGAWATCH_GPU=cpu`.

---

## Running tests

List the tests registered for your platform and build options:

```sh
"$YUGOC" test --list
```

Run tests with the same `--option` flags you used to build (for example,
`--option clang=...` and `--option enable-gpl=true` or `--option media-backend=none`):

```sh
# Run standalone player and subtitle checks
"$YUGOC" test --release --option clang="$YUGO_LLVM_PREFIX/bin/clang" --option media-backend=none

# Run tests by label on macOS (labels include: kernels, codecs, containers, playback, rendering)
"$YUGOC" test --release --option clang="$YUGO_LLVM_PREFIX/bin/clang" --option enable-gpl=true kernels
```

On Linux, the test suite covers Vulkan HDR output/measurement, debanding,
shared-picture transfer, device changes, shader hooks, and (if `mutter` is
installed) headless Wayland window tests.

---

## Troubleshooting

| Symptom | What to do |
| --- | --- |
| `GPL version 2/3 or later. Choose LGPL FFmpeg or allow GPL libraries with --option enable-gpl=true` | Your system/Homebrew FFmpeg includes GPL components. Either add `--option enable-gpl=true`, build an LGPL FFmpeg with `scripts/build_backend.py`, or build standalone with `--option media-backend=none`. |
| `clang` not found or wrong LLVM version on macOS | Pass `--option clang="$(brew --prefix llvm@22)/bin/clang"` to `yugoc build`. |
| `libass` or `ffmpeg` not found on macOS | Install with `brew install libass ffmpeg`, or point directly to custom prefixes with `--option libass-root=...` and `--option media-root=...`. |
| `vulkan >= 1.4.317` not found on Linux | Install newer Vulkan headers / Vulkan SDK and add its `pkgconfig` directory to `PKG_CONFIG_PATH`. |
| `wayland-protocols` XML missing on Linux | Install `wayland-protocols-devel` (Fedora) or `wayland-protocols` (Debian/Ubuntu), or pass `--option wayland-protocols=/path/to/wayland-protocols`. |
| Vulkan fails to initialize on Linux | Try `BULGAWATCH_GPU=cpu build/release/bulgawatch file.mkv` to verify playback on the CPU path, or check `vulkaninfo` for your GPU driver. |
| `yugo-bindgen` or stdlib missing | Keep Yugo's installed `bin/` and `lib/` directories together; copying `yugoc` alone is not enough. |

Next steps: read [Everyday usage](usage.md) for controls and `config.txt`, or
[How BulgaWatch works](how-it-works.md) to see what's happening under the hood.
