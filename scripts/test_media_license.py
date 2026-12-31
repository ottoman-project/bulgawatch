"""Exercise the player's license checks without requiring multiple FFmpeg installations."""
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LIBRARIES = ("avformat", "avcodec", "avfilter", "avutil")
LGPL = "LGPL version 2.1 or later"
GPL = "GPL version 3 or later"


def check_policy(compiler, source):
    probe = source / "probe"
    output = source / "media-license.txt"
    headers = source / "include"
    for lib in LIBRARIES:
        (headers / f"lib{lib}").mkdir(parents=True)
    version = headers / "libavutil/version.h"
    version.write_text("")

    def configure(*, provider="ffmpeg", gpl=False, error=None, **licenses):
        for lib in LIBRARIES:
            header = headers / f"lib{lib}/{lib}.h"
            header.write_text(f'static const char *{lib}_license(void) {{ return "{licenses.get(lib, LGPL)}"; }}\n')
        subprocess.run([compiler, "-I", headers, ROOT / "scripts/media_license.c", "-o", probe],
                       check=True, timeout=30)
        command = [sys.executable, ROOT / "scripts/check_media_license.py", "--probe", probe,
                   "--include", headers, "--provider", provider, "--output", output]
        if gpl:
            command.append("--enable-gpl")
        result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=30)
        if error:
            assert result.returncode and error in result.stdout, result.stdout
            return
        assert result.returncode == 0, result.stdout
        report = output.read_text()
        for lib in LIBRARIES:
            assert f"lib{lib}: {licenses.get(lib, LGPL)}" in report, report
        return report

    configure(avutil="LGPL version 3 or later")
    for lib in LIBRARIES:
        configure(error=f"lib{lib}: GPL", **{lib: GPL})
    configure(gpl=True, avformat="GPL version 2 or later", avcodec=GPL)
    for license_name in ("nonfree and unredistributable", "unknown", ""):
        configure(gpl=True, avfilter=license_name, error="Unsupported or missing libavfilter")
    configure(provider="librempeg", error="Librempeg requires")
    version.write_text("/* This file is part of FFmpeg. */\n")
    configure(provider="librempeg", gpl=True, error="Selected librempeg but found FFmpeg")
    version.write_text("/* This file is part of Librempeg */\n")
    configure(error="Librempeg requires")
    assert "GPLv3+" in configure(gpl=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check_policy(sys.argv[1] if len(sys.argv) > 1 else "cc", Path(directory))
