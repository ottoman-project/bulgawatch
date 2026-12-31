#!/usr/bin/env python3
"""Build a supplied FFmpeg/librempeg checkout out of tree; never edit its source."""
import argparse
import json
import hashlib
import tarfile
import tempfile
from pathlib import Path
import subprocess
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--provider", choices=("ffmpeg", "librempeg"), required=True)
    license_mode = parser.add_mutually_exclusive_group()
    license_mode.add_argument("--enable-lgpl", dest="enable_gpl", action="store_false",
                              help="build FFmpeg with GPL components disabled (default)")
    license_mode.add_argument("--enable-gpl", action="store_true",
                              help="enable GPL components and version 3 (required for librempeg)")
    parser.set_defaults(enable_gpl=False)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.provider == "librempeg" and not args.enable_gpl:
        parser.error("librempeg requires --enable-gpl. For LGPL-only builds, use FFmpeg.")
    source = args.source.expanduser().resolve()
    version = source / "libavutil/version.h"
    if args.provider == "ffmpeg" and version.is_file() and "part of Librempeg" in version.read_text():
        parser.error("librempeg checkout detected. Use --provider librempeg --enable-gpl.")
    build = args.build.expanduser().resolve()
    if build == source or source in build.parents:
        parser.error("build directory must be outside the source checkout")
    if args.jobs < 1:
        parser.error("jobs must be positive")
    revision = subprocess.check_output(["git", "-C", str(source), "rev-parse", "HEAD"], text=True).strip()
    dirty = subprocess.check_output(["git", "-C", str(source), "status", "--porcelain", "--untracked-files=no"], text=True)
    if dirty:
        parser.error("dependency checkout has tracked changes; use a clean revision")
    build.mkdir(parents=True, exist_ok=True)
    prefix = build / "install"
    config = {"provider": args.provider, "source": str(source), "revision": revision,
              "prefix": str(prefix), "flags": ["--enable-shared", "--disable-static", "--disable-programs",
              "--disable-doc", "--disable-debug", "--disable-autodetect", "--enable-pthreads",
              "--disable-nonfree"]}
    if args.enable_gpl:
        config["flags"].extend(["--enable-gpl", "--enable-version3"])
    else:
        config["flags"].append("--disable-gpl")
    if sys.platform == "darwin":
        config["flags"].append("--enable-videotoolbox")
    patch = None
    if args.provider == "librempeg" and revision == "5529f3783d62ff0fbf5c76b032bf63a830c55f70":
        patch = Path(__file__).resolve().parent.parent / "native/patches/librempeg-darwin-sme.patch"
        config["patch_sha256"] = hashlib.sha256(patch.read_bytes()).hexdigest()
    manifest = build / "bulgawatch-backend.json"
    if manifest.exists() and json.loads(manifest.read_text()) != config:
        parser.error("dependency configuration changed; choose a new build directory")
    manifest.write_text(json.dumps(config, indent=2) + "\n")
    if patch:
        exported = build / "source"
        if not exported.exists():
            with tempfile.TemporaryDirectory(prefix=".source-", dir=build) as temporary:
                staged = Path(temporary) / "source"
                staged.mkdir()
                archive = Path(temporary) / "source.tar"
                subprocess.run(["git", "-C", str(source), "archive", "--format=tar",
                                "--output=" + str(archive), revision], check=True, timeout=60)
                with tarfile.open(archive) as contents:
                    contents.extractall(staged, filter="data")
                with patch.open("rb") as patch_input:
                    subprocess.run(["patch", "-p1", "--forward"], cwd=staged, stdin=patch_input,
                                   check=True, timeout=30)
                staged.rename(exported)
        source = exported
    log_path = build / "backend.log"
    print(f"Building {args.provider} {revision}; log: {log_path}", flush=True)
    try:
        with log_path.open("w") as log:
            subprocess.run([str(source / "configure"), "--prefix=" + str(prefix)] + config["flags"],
                           cwd=build, check=True, timeout=180, stdout=log, stderr=subprocess.STDOUT)
            subprocess.run(["make", "-j", str(args.jobs)], cwd=build, check=True,
                           stdout=log, stderr=subprocess.STDOUT)
            subprocess.run(["make", "install"], cwd=build, check=True, stdout=log, stderr=subprocess.STDOUT)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        print("\n".join(log_path.read_text(errors="replace").splitlines()[-60:]))
        raise
    print(f"{args.provider} {revision}: {prefix}")


if __name__ == "__main__":
    main()
