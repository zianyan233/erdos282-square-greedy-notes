#!/usr/bin/env bash
# Check the local files and each named theorem in one additional combined pass.
set -euo pipefail
base=$(realpath "$(dirname "$0")/../..")
sources=("$base/proofs/TerminalLCM.lean" "$base/proofs/TerminalPell.lean" "$base/proofs/OffsetDescent.lean")
audit=$(mktemp "$base/r3/lean/TerminalAuditXXXXXXXX.lean")
log="$base/r3/lean/lean.log"
trap 'rm -f "$audit"' EXIT
cat "${sources[0]}" > "$audit"
for file in "${sources[@]:1}"; do
  tail -n +2 "$file" | sed 's|^/-!|/-|' >> "$audit"
done
echo '#check type_of% @Erdos282.erdos_282.variants.sq' >> "$audit"
echo '#check OMA.TerminalLCM.upstream_charge' >> "$audit"
echo '#check OMA.TerminalLCM.gauss_budget' >> "$audit"
echo '#check OMA.TerminalPell.triples' >> "$audit"
echo '#check OMA.OffsetDescent.gap' >> "$audit"
echo '#check OMA.OffsetDescent.rank_deficit' >> "$audit"
for file in "${sources[@]}"; do
  awk '/^namespace OMA/ {ns=$2} /^theorem / {print "#print axioms " ns "." $2}' "$file" >> "$audit"
done
cd $FORMAL_CONJECTURES_DIR
{
  echo "Lean project $PWD"
  git rev-parse HEAD
  sha256sum "${sources[@]}" FormalConjectures/ErdosProblems/282.lean
  cat lean-toolchain
  for file in "${sources[@]}"; do
    echo "Compiling $file"
    flock /tmp/math-sprint-lean-build.lock lake env lean "$file"
  done
  echo "Checking target, arithmetic hypotheses and all theorem dependencies"
  flock /tmp/math-sprint-lean-build.lock lake env lean "$audit"
} | tee "$log"
python3 - "$log" "${sources[@]}" <<'PY' | tee -a "$log"
from pathlib import Path
import re
import sys
out=Path(sys.argv[1]).read_text()
assert not re.search(r'warning:|error[(:]|sorryAx',out)
names=set()
for file in sys.argv[2:]:
    src=Path(file).read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',src)
    ns=re.search(r'^namespace (OMA\.\w+)',src,re.M).group(1)
    found={ns+'.'+x for x in re.findall(r'^theorem ([\w.]+)',src,re.M)}
    assert len(found)==len(re.findall(r'\btheorem\b',src))
    names |= found
entries=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",out,re.M)
entries += [(name,'') for name in re.findall(r"^'([^']+)' does not depend on any axioms",out,re.M)]
assert names and names=={n for n,_ in entries} and len(names)==len(entries),(names-{n for n,_ in entries},entries)
for n,ax in entries:
    assert (set(ax.split(', ')) if ax else set()) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
print(f'PASS. Checked {len(entries)} Lean theorems with standard axioms only.')
PY
