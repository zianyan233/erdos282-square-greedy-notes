#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
up=$FORMAL_CONJECTURES_DIR
tmp=$(mktemp -d /tmp/labB-recycle-audit.XXXXXXXX)
trap 'rm -- "$tmp"/*; rmdir "$tmp"' EXIT
test "$(git -C "$up" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
files=(../../sq-repo/lean/GreedyTransfer.lean ../../proofs/StrictOrbit.lean Reset.lean Pair.lean)
sha256sum "${files[@]}"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' "${files[@]}"; then exit 1; fi
cp "${files[@]}" "$tmp/"
export LEAN_PATH="$tmp"
for f in GreedyTransfer StrictOrbit Reset Pair; do
  if test "$f" = Reset; then sed -n 's/^theorem \([^ ]*\).*/#print axioms OMA.Reset.\1/p' Reset.lean >> "$tmp/Reset.lean"; fi
  if test "$f" = Pair; then sed -n 's/^theorem \([^ ]*\).*/#print axioms OMA.TwoCuts.\1/p' Pair.lean >> "$tmp/Pair.lean"; fi
  (cd "$up" && flock /tmp/math-sprint-lean-build.lock lake env lean -s65536 --root="$tmp" -o "$tmp/$f.olean" "$tmp/$f.lean") | tee "$tmp/$f.audit"
done
python3 - "$tmp" <<'PY'
from pathlib import Path
import sys,re
expected=[ns+'.'+n for name,ns in [('Reset','Reset'),('Pair','TwoCuts')] for n in re.findall(r'^theorem (\w+)',Path(name+'.lean').read_text(),re.M)]
s=''.join(Path(sys.argv[1],x+'.audit').read_text() for x in ['Reset','Pair'])
found=[]
for line in s.splitlines():
    m=re.fullmatch(r"'OMA\.((?:Reset|TwoCuts)\.\w+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
    assert m,line
    found.append(m[1])
    if m[2]: assert set(m[2].split(', ')) <={'propext','Classical.choice','Quot.sound'},line
assert found==expected and found
print('PASS',len(found),'theorems')
PY
