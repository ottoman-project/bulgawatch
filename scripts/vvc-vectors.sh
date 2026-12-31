#!/bin/bash
set -euo pipefail
root=https://www.itu.int/wftp3/av-arch/jvet-site/bitstream_exchange/VVC/draft_conformance/draft6
sums="$(cd "$(dirname "$0")" && pwd)/vvc-vectors.sha256"
if [ "${1:-}" = --one ]; then
  out="$2"; zip="$3"; name="${zip%.zip}"
  [ -d "$out/$name" ] && exit 0
  curl -fsS --retry 3 --max-time 300 -o "$out/$zip" "$root/$zip" || { echo "unavailable: $zip" >&2; exit 0; }
  if [ -s "$sums" ]; then
    want="$(awk -v f="$zip" '$2 == f {print $1}' "$sums")"; have="$(shasum -a 256 "$out/$zip" | cut -d' ' -f1)"
    if [ "$want" != "$have" ]; then echo "checksum mismatch: $zip" >&2; rm -f "$out/$zip"; exit 1; fi
  else shasum -a 256 "$out/$zip" | awk -v f="$zip" '{print $1"  "f}' > "$out/$zip.sum"; fi
  mkdir -p "$out/$name.part"
  unzip -qjo "$out/$zip" '*.bit' '*.md5' '*.txt' '*.yuv.md5' -d "$out/$name.part" 2>/dev/null || true
  rm -f "$out/$zip"; mv "$out/$name.part" "$out/$name"
  exit 0
fi
out="${1:-build/vvc-vectors}"; mkdir -p "$out"
if [ -s "$sums" ]; then awk '{print $2}' "$sums"; else
  curl -fsS "$root/" | grep -oE '[A-Za-z0-9_]+\.zip"' | tr -d '"' | sort -u | grep -vE '422|444|^ACT_|^PALETTE'
fi | xargs -P 8 -n 1 "$0" --one "$out"
