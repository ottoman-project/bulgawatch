#!/bin/bash
set -euo pipefail
out="${1:-build/vvc-tools}"; mkdir -p "$out/bin"; out="$(cd "$out" && pwd)"
build() {
  local name="$1" tag="$2" commit="$3" app="$4"
  local src="$out/$name"
  if [ ! -d "$src/.git" ]; then
    git clone -q --depth 1 --branch "$tag" "https://github.com/fraunhoferhhi/$name.git" "$src"
  fi
  # An annotated tag and its commit have different ids, so check the commit.
  local actual; actual="$(git -C "$src" rev-parse HEAD)"
  if [ "$actual" != "$commit" ]; then echo "$name $tag is $actual, expected $commit" >&2; exit 1; fi
  cmake -S "$src" -B "$src/build" -G Ninja -DCMAKE_BUILD_TYPE=Release -DBUILD_SHARED_LIBS=OFF >/dev/null
  cmake --build "$src/build" --target "$app" -j "${JOBS:-4}" >/dev/null
  cp "$(find "$src/bin" -type f -name "$app" | head -1)" "$out/bin/$app"
  cmake --build "$src/build" --target clean >/dev/null
}
VVENC="${VVENC_COMMIT:-9428ea8636ae7f443ecde89999d16b2dfc421524}"; VVDEC="${VVDEC_COMMIT:-fa9cc9ddea5fa714641cc24b5904b69512f7e218}"
build vvenc v1.14.0 "$VVENC" vvencapp &
first=$!
build vvdec v3.3.0 "$VVDEC" vvdecapp &
wait $first; wait $!
"$out/bin/vvencapp" --version | head -2; "$out/bin/vvdecapp" --version | head -2
