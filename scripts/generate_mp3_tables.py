"""Build native prefix lookups from the ISO dist10 Annex B numeric tables."""
import argparse
import hashlib
from pathlib import Path
import re

from generate_codec_tables import array


def read_table(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected numeric table in {path}")
    return data.decode("ascii")


def integer_table(name, values):
    rows = [", ".join(map(str, values[i:i+12])) for i in range(0, len(values), 12)]
    return f"public let {name}: [i32;{len(values)}] = [\n    " + ",\n    ".join(rows) + "\n]\n"


def generate(huffcode, dewindow):
    book_index = [0] * 34
    linbits = [0] * 34
    prefixes = []
    tails = []
    quads = []
    for block in re.split(r"^\.table ", huffcode, flags=re.M)[1:]:
        header, *rows = block.splitlines()
        book, width, height, escape = map(int, header.split())
        linbits[book] = escape
        if not width:
            continue
        words = {}
        for line in rows:
            row = line.split()
            if line.startswith(".reference"):
                book_index[book] = book_index[int(row[1])]
            elif row and row[0].isdigit():
                *coords, size, code = row
                symbol = int(coords[0]) if len(coords) == 1 else 16 * int(coords[0]) + int(coords[1])
                assert len(code) == int(size) and symbol not in words
                words[symbol] = code
        if words:
            assert len(words) == width * height
            if book < 32:
                book_index[book] = len(prefixes) // 512
                for key in range(512):
                    prefix = f"{key:09b}"
                    direct = next(((s, w) for s, w in words.items() if prefix.startswith(w)), None)
                    if direct:
                        sym, word = direct
                        x, y = divmod(sym, 16)
                        used = len(word) + bool(x) + bool(y)
                        if used <= len(prefix) and not (escape and 15 in (x,y)):
                            signs = iter(prefix[len(word):])
                            if x and next(signs) == "1":
                                x = -x
                            if y and next(signs) == "1":
                                y = -y
                            prefixes.append(used | ((x & 255) << 8) | ((y & 255) << 16))
                        else:
                            prefixes.append(0x1000000 | (sym << 5) | len(word))
                        continue
                    suffixes = {w[9:]: (s << 5) + len(w) for s, w in words.items() if w.startswith(prefix)}
                    depth = max(map(len, suffixes))
                    prefixes.append(-1 - (len(tails) << 4 | depth))
                    for val in range(1 << depth):
                        bits = format(val, f"0{depth}b")
                        tails.append(next(entry for suffix, entry in suffixes.items() if bits.startswith(suffix)))
            else:
                for key in range(1024):
                    bits = f"{key:010b}"
                    sym, w = next((s, w) for s, w in words.items() if bits.startswith(w))
                    pos = len(w)
                    values = 0
                    for k in range(4):
                        if sym & (8 >> k):
                            values |= (1 + 2 * int(bits[pos])) << (2 * k)
                            pos += 1
                    quads.append(values << 4 | pos)
    values = [(int(i), float(v)) for i, v in re.findall(r"D\[\s*(\d+)\]=\s*(-?[\d.]+)", dewindow)]
    assert [i for i, _ in values] == list(range(512))
    window = [str(round(v * 65536) / 65536) for _, v in values]
    rows = [", ".join(window[i:i+8]) for i in range(0, 512, 8)]
    return ("// Generated from ISO/IEC 11172-3 Annex B, tables B.3 and B.7.\n"
            "// Regenerate with scripts/generate_mp3_tables.py.\n"
            + array("book_index", book_index, "u8") + array("linbits", linbits, "u8")
            + integer_table("prefix", prefixes) + array("tails", tails) + array("quads", quads)
            + "public const window: [f32;512] = [\n    " + ",\n    ".join(rows) + "\n]\n")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("huffcode", type=Path)
    p.add_argument("dewindow", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    text = generate(read_table(args.huffcode, "ffe34a6725227e4649eb6104b772e4a96203da2b8a08c5a9912aef403f53cdb7"),
                    read_table(args.dewindow, "0998ea42d245e615c4bac39afe80f5877bd28db084b3992cb0c95d8c66bf5819"))
    dest = Path(__file__).resolve().parents[1] / "src/codecs/mp3/mp3_tables.yugo"
    if args.check:
        if dest.read_text() != text:
            raise SystemExit(f"Stale {dest}")
    else:
        dest.write_text(text)


if __name__ == "__main__":
    main()
