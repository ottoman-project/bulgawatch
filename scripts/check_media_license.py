"""Check the libraries loaded by the native media probe and write the install report."""
import argparse
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--provider", choices=("ffmpeg", "librempeg"), required=True)
    parser.add_argument("--probe", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--include", type=Path)
    parser.add_argument("--enable-gpl", action="store_true")
    args = parser.parse_args()

    include = args.include
    if include is None:
        include = Path(subprocess.check_output(
            ["pkg-config", "--variable=includedir", "libavutil"], text=True).strip())
    header = include / "libavutil/version.h"
    if not header.is_file():
        parser.error(f"Missing provider header {header}")
    # Some librempeg revisions report LGPL through the FFmpeg ABI.
    version = header.read_text()
    if args.provider == "librempeg" and "part of FFmpeg" in version:
        parser.error("Selected librempeg but found FFmpeg headers. Check media-root or PKG_CONFIG_PATH.")
    provider = "librempeg" if "part of Librempeg" in version else args.provider
    opt_in = "--option enable-gpl=true"
    report = [f"Media provider: {provider}"]
    if provider == "librempeg":
        if not args.enable_gpl:
            parser.error(f"Librempeg requires {opt_in}. For LGPL-only builds, use FFmpeg.")
        report.append("Librempeg is treated as GPLv3+ regardless of the library reports below.")

    output = subprocess.check_output([args.probe.resolve()], text=True)
    for lib in ("libavformat", "libavcodec", "libavfilter", "libavutil"):
        entry = re.search(rf"^{lib}: (.*)$", output, re.MULTILINE)
        license_name = entry[1] if entry else ""
        if not re.fullmatch(r"(LGPL version (2\.1|3)|GPL version (2|3)) or later", license_name):
            parser.error(f"Unsupported or missing {lib} license '{license_name}'. Check the provider build and disable nonfree components.")
        if license_name.startswith("GPL ") and not args.enable_gpl:
            parser.error(f"{entry[0]}. Choose LGPL FFmpeg or allow GPL libraries with {opt_in}.")
        report.append(entry[0])
    args.output.write_text("\n".join(report) + "\n")


if __name__ == "__main__":
    main()
