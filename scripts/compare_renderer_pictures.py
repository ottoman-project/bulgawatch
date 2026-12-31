#!/usr/bin/env python3
import math
from pathlib import Path
import struct
import sys


def pictures(path):
    data, at = Path(path).read_bytes(), 0
    while at < len(data):
        name = data[at:at + 32].split(b"\0")[0].decode()
        width, height, size = struct.unpack_from("=3i", data, at + 32)
        at += 44
        body = data[at:at + width * height * size]
        at += len(body)
        yield name, width, height, struct.unpack(f"={len(body) // 2}e", body) if size == 8 else body


def main():
    a, b = (list(pictures(p)) for p in sys.argv[1:3])
    assert [p[:3] for p in a] == [p[:3] for p in b], "The files hold different pictures"
    worst = 0
    for (name, width, _, left), (_, _, _, right) in zip(a, b):
        if isinstance(left, bytes):
            errors = [abs(x - y) for x, y in zip(left, right)]
        else:
            scale = [max(1, *map(abs, left[i & ~3:(i & ~3) + 3])) for i in range(len(left))]
            errors = [abs(x - y) * 255 / unit for x, y, unit in zip(left, right, scale)]
        most = max(errors) if all(map(math.isfinite, errors)) else math.inf
        at = errors.index(most) // 4
        print(f"{name:32} worst {most:8.4f} at {at % width},{at // width}  mean {sum(errors) / len(errors):.5f}")
        worst = max(worst, most)
    print(f"{len(a)} pictures, worst difference {worst:.4f} of 255")
    return worst > (float(sys.argv[3]) if len(sys.argv) > 3 else 1)


if __name__ == "__main__":
    sys.exit(main())
