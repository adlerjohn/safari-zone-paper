#!/usr/bin/env bash
# Build Pokémon FireRed (USA) v1.0 from the pret decompilation and check that
# it is byte-identical to the retail cartridge (SHA1 41cb23d8...).
#
# The built ROM stays in the work directory; it is never committed.
# Usage: tools/build_rom.sh [workdir]      (default: ./rom-build, gitignored)
# Needs: git, gcc, make, libpng-dev, binutils-arm-none-eabi.
set -euo pipefail

WORK="${1:-$(pwd)/rom-build}"
AGBCC_REV="da598c1d918402c42c0c0d7128ba14567f3175e9"
POKEFIRERED_REV="ce6406d8c2eaf46d543c8a2606de0c3cb1951982"
RETAIL_SHA1="41cb23d8dccc8ebd7c649cd8fbb58eeace6e2fdc"

mkdir -p "$WORK"
cd "$WORK"
[ -d agbcc ] || git clone -q https://github.com/pret/agbcc
[ -d pokefirered ] || git clone -q https://github.com/pret/pokefirered
git -C agbcc checkout -q "$AGBCC_REV"
git -C pokefirered checkout -q "$POKEFIRERED_REV"

if [ ! -x pokefirered/tools/agbcc/bin/agbcc ]; then
  (cd agbcc && ./build.sh && ./install.sh ../pokefirered)
fi

(cd pokefirered && make tools -j"$(nproc)" && make compare -j"$(nproc)")

got="$(sha1sum pokefirered/pokefirered.gba | cut -d' ' -f1)"
if [ "$got" != "$RETAIL_SHA1" ]; then
  echo "SHA1 mismatch: $got" >&2
  exit 1
fi
echo "pokefirered.gba matches retail FireRed (USA) v1.0: $got"
