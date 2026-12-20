#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=${FORMAL_CONJECTURES_DIR:-$FORMAL_CONJECTURES_DIR}
cache="$here/.cache"
mkdir -p "$cache"
cd "$repo"
if ! cmp -s "$here/../sq-repo/lean/LocalObstructions.lean" "$cache/LocalObstructions.lean"; then
  cp "$here/../sq-repo/lean/LocalObstructions.lean" "$cache/LocalObstructions.lean"
fi
for module in LocalObstructions PellStep; do
  src="$here/$module.lean"
  if [ "$module" = LocalObstructions ]; then src="$cache/LocalObstructions.lean"; fi
  if [ "$src" -nt "$cache/$module.olean" ]; then
    flock /tmp/math-sprint-lean-build.lock lake env lean -R "$(dirname "$src")" -o "$cache/$module.olean" "$src"
  fi
done
LEAN_PATH="$cache:${LEAN_PATH:-}" flock /tmp/math-sprint-lean-build.lock lake env lean "$here/PellTail.lean"
