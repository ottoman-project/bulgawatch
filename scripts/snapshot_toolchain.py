#!/usr/bin/env python3
"""Snapshot a built Yugolang toolchain without modifying its source repository."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile


def digest(path):
    result = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def inputs(source):
    files = {}
    for name in ("yugoc", "yugo-bindgen"):
        files["bin/" + name] = source / "build/release" / name
    files["lib/libyugo_runtime.a"] = source / "build/release/libyugo_runtime.a"
    if sys.platform == "darwin":
        files["lib/libyugo_gpu_metal.a"] = source / "build/release/libyugo_gpu_metal.a"
    for flavor in ("instrumented", "deterministic"):
        name = "libyugo_runtime_" + flavor + ".a"
        candidate = source / "build/release" / name
        if candidate.is_file():
            files["lib/" + name] = candidate
    # Modules can embed data files, including the Unicode tables. Mirror the
    # installed library and build API so yugoc can run away from its checkout.
    for directory, destination in (("stdlib", "lib/yugo"), ("tools/build", "lib/yugo-build")):
        root = source / directory
        for path in sorted(root.rglob("*")):
            if path.is_file() and path.name != ".DS_Store":
                files[destination + "/" + path.relative_to(root).as_posix()] = path
    if "lib/yugo-build/build/build.yugo" not in files:
        raise RuntimeError("source has no Yugo build library")
    files["include/yugo/gpu_runtime.h"] = source / "include/yugo/gpu_runtime.h"
    if not any(key.startswith("lib/yugo/core/") for key in files):
        raise RuntimeError("source has no core standard library")
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--configure-local", action="store_true",
                        help="select this snapshot in a new project yugo.local.toml")
    args = parser.parse_args()
    source = args.source.expanduser().resolve()
    output = args.output.expanduser().resolve()
    if output == source or source in output.parents:
        parser.error("snapshot must be outside the Yugolang repository")
    if output.exists():
        parser.error("output already exists; choose a new snapshot directory")
    settings = Path(__file__).resolve().parents[1] / "yugo.local.toml"
    if args.configure_local and settings.exists():
        parser.error("yugo.local.toml exists; omit --configure-local and update its path and hash manually")
    files = inputs(source)
    before = {name: digest(path) for name, path in files.items()}
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".toolchain-", dir=output.parent) as temporary:
        staged = Path(temporary) / "toolchain"
        staged.mkdir()
        for name, path in files.items():
            target = staged / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
            if digest(target) != before[name]:
                raise RuntimeError("source changed during copy: " + str(path))
        after = {name: digest(path) for name, path in inputs(source).items()}
        if before != after:
            raise RuntimeError("toolchain changed while copying; retry after the build finishes")
        manifest = {"source": str(source), "sha256": before}
        (staged / "snapshot.json").write_text(json.dumps(manifest, indent=2) + "\n")
        staged.rename(output)
    checksum = digest(output / "snapshot.json")
    if args.configure_local:
        local_path = output.relative_to(settings.parent) if settings.parent in output.parents else output
        with settings.open("x") as local:
            local.write(f'[toolchain.bulgawatch]\npath = {json.dumps(str(local_path), ensure_ascii=False)}\n'
                        f'snapshot-sha256 = "{checksum}"\n\n[options]\ntoolchain-mode = "snapshot"\n')
    print(json.dumps({"toolchain": str(output), "snapshot_sha256": checksum,
                      "compiler_sha256": before["bin/yugoc"], "files": len(files)}, indent=2))


if __name__ == "__main__":
    main()
