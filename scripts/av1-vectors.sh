#!/bin/bash
set -euo pipefail
root=https://storage.googleapis.com/aom-test-data
if [ "${1:-}" = --one ]; then
  file="$2/$3"
  [ -s "$file" ] && [ -s "$file.md5" ] && exit 0
  curl -fsS --max-time 100 -o "$file.part" "$root/$3" && curl -fsS --max-time 30 -o "$file.md5" "$root/$3.md5" && mv "$file.part" "$file" || echo "unavailable: $3" >&2
  exit 0
fi
out="${1:-build/av1-vectors}"; mkdir -p "$out"
{
  for d in b8 b10; do for q in 00 07 15 23 31 39 47 55 63; do echo av1-1-$d-00-quantizer-$q.ivf; done; done
  for w in 16 18 32 34 64 66 196 198 200 202 208 210 224 226; do for h in 16 18 32 34 64 66 196 198 200 202 208 210 224 226; do
    if { [ $w -lt 100 ] && [ $h -lt 100 ]; } || { [ $w -gt 100 ] && [ $w = $h ]; }; then echo av1-1-b8-01-size-${w}x$h.ivf; fi
  done; done
  printf '%s\n' av1-1-b8-02-allintra.ivf av1-1-b8-03-sizeup.mkv av1-1-b8-03-sizedown.mkv av1-1-b8-04-cdfupdate.ivf av1-1-b8-05-mv.ivf av1-1-b8-06-mfmv.ivf \
    av1-1-b8-22-svc-L1T2.ivf av1-1-b8-22-svc-L2T1.ivf av1-1-b8-22-svc-L2T1-2.ivf av1-1-b8-22-svc-L2T2.ivf av1-1-b8-22-svc-L2T2-2.ivf av1-1-b8-23-film_grain-50.ivf av1-1-b10-23-film_grain-50.ivf av1-1-b10-24-monochrome.ivf \
    av1-1-b8-16-intra_only-intrabc-extreme-dv.ivf av1-1-b8-24-monochrome.ivf
} | xargs -P 8 -n 1 "$0" --one "$out"
ls "$out" | grep -vc md5
