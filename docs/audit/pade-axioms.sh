#!/usr/bin/env bash
set -eu -o pipefail
base=$(realpath "$(dirname "$0")/..")
src="$base/proofs/PadeHeight.lean"
tmp=$(mktemp "$base/audit/PadeCheckXXXXXXXX.lean")
trap 'rm -f "$tmp"' EXIT
cat "$src" > "$tmp"
echo '#check type_of% @Erdos282.erdos_282.variants.sq' >> "$tmp"
awk '/^theorem / {print "#print axioms OMA.PadeHeight." $2}' "$src" >> "$tmp"
cd $FORMAL_CONJECTURES_DIR
{
  echo "Project: $PWD"
  echo "Source hashes:"
  sha256sum "$src" FormalConjectures/ErdosProblems/282.lean
  cat lean-toolchain
  echo "Auditing declarations against the imported upstream type."
  flock /tmp/math-sprint-lean-build.lock lake env lean "$tmp"
} | tee "$base/audit/pade-axioms.log"
if grep -E 'sorryAx|warning:|error:' "$base/audit/pade-axioms.log"; then exit 1; fi
