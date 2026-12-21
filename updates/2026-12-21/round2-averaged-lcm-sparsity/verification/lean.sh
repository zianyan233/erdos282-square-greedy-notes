#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
cd -- "$(dirname "$0")/.."
BUILD_DIR=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf -- "$BUILD_DIR"' EXIT
source verification/env.sh
date -u
test "$(git --no-optional-locks -C "$shared" rev-parse HEAD)" = "$pin"
target=FormalConjectures/ErdosProblems/282.lean
git --no-optional-locks -C "$shared" diff --exit-code HEAD -- "$target"
test "$(cat "$shared"/lean-toolchain)" = leanprover/lean4:v4.33.1
echo "Upstream $pin"
run_lean --version
local_sources=("$root"/lean/{Amplify,Progression,Sieve,Count,Classes,Runs,Rectangle,Projection}.lean)
diff -u <(printf '%s\n' "${local_sources[@]}" | sort) <(find "$root/lean" -name '*.lean' -type f | sort)
sources=("${refs[@]}" "${local_sources[@]}")
sha256sum "$shared/$target" "${sources[@]}" verification/{env.sh,lean.sh,audit.py} | tee "$build/hashes"
if grep -nE '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)\b' "${sources[@]}"; then
  echo 'Forbidden token'
  exit 1
fi
echo 'Source scan passed'
python3 -B verification/audit.py prepare "$build" "${sources[@]}"
for src in "${sources[@]}"; do
  echo "Building $src"
  compile_module "$src" >"$build/compile.log" 2>&1 || { cat "$build/compile.log"; exit 1; }
  if grep -vE "^(Checking [[:alnum:]_]+|'[^']+' (depends on axioms: \[[^]]*\]|does not depend on any axioms))$" "$build/compile.log"; then
    echo "Unexpected compiler output"
    exit 1
  fi
done
run_lean --root="$build" "$build/Audit.lean" 2>&1 | tee "$build/report.txt"
python3 -B verification/audit.py check "$build" "${sources[@]}"
sha256sum --quiet -c "$build/hashes"
echo 'PASS source hashes, clean Lean build, dependency audit'
date -u
