#!/usr/bin/env bash
set -euo pipefail
base=$(realpath "$(dirname "$0")/../..")
src="$base/proofs/PrimeSlice.lean"
tmp=$(mktemp "$base/r2/audit/SliceAuditXXXXXXXX.lean")
trap 'rm -f "$tmp"' EXIT
cat "$src" > "$tmp"
echo '#check type_of% @Erdos282.erdos_282.variants.sq' >> "$tmp"
echo '#check OMA.PrimeSlice.upstream_count' >> "$tmp"
echo '#check OMA.PrimeSlice.upstream_seven_thirds' >> "$tmp"
echo '#check OMA.PrimeSlice.pivot_difference' >> "$tmp"
awk '/^theorem / {print "#print axioms OMA.PrimeSlice." $2}' "$src" >> "$tmp"
cd $FORMAL_CONJECTURES_DIR
{
  echo "Project $PWD"
  git rev-parse HEAD
  sha256sum "$src" FormalConjectures/ErdosProblems/282.lean
  cat lean-toolchain
  echo "Compiling $src"
  flock /tmp/math-sprint-lean-build.lock lake env lean "$src"
  echo "Checking target and all theorem dependencies"
  flock /tmp/math-sprint-lean-build.lock lake env lean "$tmp"
} | tee "$base/r2/audit/lean.log"
python3 - "$src" "$base/r2/audit/lean.log" <<'PY'
import re, sys
from pathlib import Path
src=Path(sys.argv[1]).read_text()
audit=Path(sys.argv[2]).read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',src)
assert not re.search(r'warning:|error[(:]|sorryAx',audit)
names={'OMA.PrimeSlice.'+x for x in re.findall(r'^theorem ([\w.]+)',src,re.M)}
entries=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",audit,re.M)
entries += [(name,'') for name in re.findall(r"^'([^']+)' does not depend on any axioms",audit,re.M)]
assert names and names=={n for n,_ in entries} and len(names)==len(entries),(names-{n for n,_ in entries},entries)
for n,ax in entries:
    assert (set(ax.split(', ')) if ax else set()) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
print(f'PASS. The Lean compiler checked {len(entries)} theorems with standard axioms only.')
PY
