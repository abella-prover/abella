#!/usr/bin/env bash
# Recreate .scratch/compat-2083 from tag v2.0.8.3 and check all
# examples with the current abella. Run from the repository root:
#   bash test/compat-2083.sh _build/default/bin/abella.exe \
#     _build/default/bin/abella_dep.exe .
# Or via dune (does not run under `dune runtest`):
#   dune build @test/compat-2083
# Dune runs actions from the build directory, so the script finds
# the real source root with `git rev-parse --show-toplevel`.
set -euo pipefail

abella="${1:?usage: compat-2083.sh ABELLA ABELLA_DEP [ROOT]}"
abella_dep="${2:?usage: compat-2083.sh ABELLA ABELLA_DEP [ROOT]}"
top="$(git rev-parse --show-toplevel 2>/dev/null || true)"
root="${top:-${3:-.}}"
tag="${TAG:-v2.0.8.3}"
out="${OUT:-.scratch/compat-2083}"

abella="$(realpath -m "$abella")"
abella_dep="$(realpath -m "$abella_dep")"
cd "$root"

if ! git rev-parse --verify --quiet "$tag" >/dev/null; then
  echo "unknown tag: $tag" >&2
  exit 1
fi

rm -rf "$out/examples" "$out/test.mk"
mkdir -p "$out"
git archive "$tag" examples | tar -x -C "$out"

"$abella_dep" -r -c -q -a "$abella" -o "$out/test.mk" "$out/examples"

jobs="${JOBS:-$(nproc 2>/dev/null || echo 4)}"
make -k -j"$jobs" -B -f "$out/test.mk" all
