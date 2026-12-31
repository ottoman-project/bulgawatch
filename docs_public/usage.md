# Everyday usage

This guide covers how to launch BulgaWatch, control playback, manage audio and
subtitle tracks, and save your preferred settings.

---

## Opening files, folders, and images

Pass one or more local files or folders on the command line:

```sh
# Single video or audio file
bulgawatch movie.mkv

# Multiple files (plays them in order as a playlist)
bulgawatch episode1.mkv episode2.mkv episode3.mkv

# A folder of media files
bulgawatch ~/Videos/Trip/

# A still image (PNG, JPEG, or WebP)
bulgawatch photo.png

# A filename that starts with a dash
bulgawatch -- -weird-filename.mp4
```

You can also open additional files from inside the window with **Command+O**
(macOS) or **Control+O** (Linux), or by dragging and dropping files onto the
window.

### Special modes

| Flag | What it does |
| --- | --- |
| `--video-only` | Play video without opening audio |
| `--audio-only` | Play audio in the terminal without opening a window |
| `--list-tracks` | Print all video, audio, and subtitle streams and their indices, then exit |
| `--probe` | Decode a file and report its frame count and basic info, then exit |
| `--stats` | Print live timing, queue, audio, and display diagnostics to `stderr` every second |

---

## Keyboard and mouse controls

Move your mouse over the window to reveal the on-screen controls (play/pause,
timeline with hover time preview and click/drag scrubbing, speed, track
buttons, mute, and fullscreen). Controls fade out automatically when idle.

### Playback and navigation

| Control | Action |
| --- | --- |
| `Space` | Pause or resume |
| `Left` / `Right` | Seek backward / forward 5 seconds |
| `Shift+Left` / `Shift+Right` | Seek backward / forward 30 seconds |
| `Option+Left` / `Option+Right` *(macOS)*<br>`Alt+Left` / `Alt+Right` *(Linux)* | Seek backward / forward 60 seconds |
| `E` / `Shift+E` | Step forward / backward one frame |
| `G` | Jump to a specific timestamp |
| `Backspace` | Restart from the beginning |
| `B` | Set A–B loop start, set loop end, then clear loop |
| `N` / `Shift+N` | Next / previous file in playlist |
| `[` / `]` | Decrease / increase speed by 0.1× (range: 0.1× to 10.0×) |
| `\` | Reset playback speed to 1.0× |
| `P` | Toggle pitch correction when changing speed |

### Audio

| Control | Action |
| --- | --- |
| `Up` / `Down` | Volume up / down |
| `M` | Mute or unmute |
| `A` | Cycle through available audio tracks |
| `Shift+Z` / `Shift+X` | Shift audio earlier / later by 0.05 s |
| `Shift+R` | Reset audio delay to 0 |

### Subtitles

| Control | Action |
| --- | --- |
| `S` | Cycle through subtitle tracks |
| `V` | Show or hide subtitles |
| `Z` / `X` | Shift subtitles earlier / later by 0.1 s |
| `R` | Reset subtitle delay to 0 |
| `+` / `-` | Increase / decrease subtitle size |
| `U` / `J` | Raise / lower subtitle vertical position |
| `0` | Reset subtitle size and vertical position |

### Video, shaders, LUTs, and window

| Control | Action |
| --- | --- |
| `F` | Toggle fullscreen |
| `O` | Toggle on-screen controls |
| `D` | Toggle GPU debanding |
| `L` | Toggle 3D LUT color grading (when `--lut` is loaded) |
| `,` / `.` | Decrease / increase LUT strength by 5% |
| `H` | Toggle custom GPU shader chain |
| `Shift+H` | Reload custom shader packages from disk without restarting |
| `C` | Save a screenshot (with subtitles) |
| `Shift+C` | Save a screenshot without subtitles |
| `Command+O` *(macOS)* / `Control+O` *(Linux)* | Open files |
| `Escape` | Leave fullscreen, or close the window |
| `Q` | Quit |

Hardware media keys (play/pause, next/previous, scrub) also work through macOS
Now Playing and Linux MPRIS.

---

## Audio tracks and subtitles

First, see what tracks are inside a file:

```sh
bulgawatch --list-tracks movie.mkv
```

Then pick tracks by index or let BulgaWatch match your preferred languages:

```sh
# Pick specific stream indices
bulgawatch --aid 1 --sid 3 movie.mkv

# Prefer Japanese audio (falling back to English) and English subtitles
bulgawatch --audio-lang ja,en --sub-lang en movie.mkv

# Load an external ASS, SSA, or SRT subtitle file with a 0.25 s delay
bulgawatch --sub-file captions.srt --sub-delay 0.25 movie.mkv

# Disable automatic sidecar subtitle loading (like movie.en.srt)
bulgawatch --sub-auto no movie.mkv
```

Other helpful audio/subtitle flags:

- `--volume 0..100` — starting volume percentage
- `--audio-channels auto|stereo|5.1|7.1` — speaker layout
- `--audio-delay SECONDS` — initial audio offset from `-10` to `10` (positive plays later)
- `--sub-scale 0.5..3` — subtitle font size multiplier
- `--sub-position 0..90` — raise subtitles by a percentage of video height

---

## Playlists, auto-next, and resume

- **Auto-next:** When you open one file in a folder of episodes, BulgaWatch can
  automatically advance to the next episode (`--auto-next yes`, on by default;
  use `--auto-next no` to stop after one file).
- **Resume:** BulgaWatch remembers where you left off and restores your
  position next time you open the file (`--resume yes` by default; pass
  `--resume no` to start from the beginning).
- **Screenshots:** Press `C` (or `Shift+C` without subtitles) to save a PNG
  screenshot. Set the output directory with `--screenshot-folder FOLDER`.

---

## Saving defaults in `config.txt`

Instead of repeating the same flags every time, save them in a plain text
configuration file:

- **macOS:** `~/Library/Application Support/BulgaWatch/config.txt`
- **Linux:** `$XDG_CONFIG_HOME/BulgaWatch/config.txt` (usually `~/.config/BulgaWatch/config.txt`)

You can also override the location with `BULGAWATCH_STATE_DIR`, point to a
specific file with `--config path/to/file.txt`, or ignore your saved config for
one run with `--config no`.

### Syntax

Write one `name = value` pair per line, using the CLI option name without the
leading `--`. Blank lines and `#` comments are ignored. Relative paths (for
`lut`, `shader`, or `screenshot-folder`) are resolved relative to the config
file's directory, and `~/` expands to your home directory.

Example `config.txt`:

```ini
# High-quality video defaults
render-quality = quality
hdr = auto

# Audio and subtitle preferences
audio-lang = ja,en
sub-lang = en
volume = 85

# Screenshots
screenshot-folder = ~/Pictures/BulgaWatch
```

**Command-line options always win:** if you pass a flag on the command line
(such as `--scale bilinear`), it overrides that line in `config.txt` for that
run. Per-file flags like `aid`, `sid`, `sub-file`, `sub-delay`, and `config`
cannot be saved in `config.txt`.

---

## Checking performance with `--stats`

Passing `--stats` prints a compact summary to `stderr` once per second and at
exit, covering:

- **Video frames:** how many frames were decoded, presented, dropped late,
  discarded on seek, or queued ahead by the video worker
- **Timing:** average and peak decode time, GPU presentation time, and display
  interval / jitter
- **Audio:** buffer occupancy, reported device latency, underruns, effective
  playback speed, and current playback position
- **A/V sync estimate:** the scheduler's measured difference between the video
  frame timestamp and the audio clock

---

For how the player works internally, see [How BulgaWatch works](how-it-works.md).
For scaling, HDR, LUTs, and custom GPU effects, see
[Video pipeline, HDR, LUTs, and custom shaders](video-and-shaders.md).
