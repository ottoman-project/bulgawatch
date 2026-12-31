"""Generate VP8 numeric tables from the RFC Editor text of RFC 6386."""
import argparse
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DIGEST = "c044997ae5e26f74dc28569f8866937412b2783e887c96e0c09372af78be411c"
TABLES = {
    "kf_b_mode_probs": 900, "k_default_coeff_probs": 1056,
    "k_coeff_entropy_update_probs": 1056, "k_mv_entropy_update_probs": 38,
    "k_default_mv_probs": 38, "dc_q_lookup": 128, "ac_q_lookup": 128,
    "mv_counts_to_probs": 24, "submv_ref_probs2": 15, "mv_partitions": 64,
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rfc", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = args.rfc.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        parser.error("expected the pinned rfc6386.txt")
    source = "\n".join(line for line in data.decode().splitlines()
                       if not line.startswith(("RFC 6386", "Bankoski,")))
    source = re.sub(r"/\*.*?\*/|//[^\n]*", "", source, flags=re.S)
    lines = ["// Generated from RFC 6386 sections 20.3, 20.13 and 20.18.",
             "// Copyright (c) 2010, 2011, Google Inc. See licenses/vp8.txt."]
    for name, count in TABLES.items():
        match = re.search(r"\b" + name + r"\s*(?:\[[^\]]*\]\s*)+=\s*\{(.*?)\}\s*;", source, re.S)
        values = re.findall(r"-?\d+", match.group(1))
        if len(values) != count:
            raise ValueError(f"{name}: expected {count}, found {len(values)}")
        kind = "i16" if name.endswith("_lookup") else "u8"
        lines.append(f"public let {name}: [{kind};{count}] = [")
        lines.extend("    " + ", ".join(values[i:i+16]) + ("," if i+16<count else "")
                     for i in range(0, count, 16))
        lines.append("]")
    output = ROOT / "src/codecs/vp8/vp8_tables.yugo"
    contents = "\n".join(lines) + "\n"
    if args.check:
        return int(output.read_text() != contents)
    output.write_text(contents)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
