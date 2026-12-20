#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
up=${FORMAL_CONJECTURES_DIR:-$FORMAL_CONJECTURES_DIR}
lock=/tmp/math-sprint-lean-build.lock
tmp=$(mktemp -d /tmp/sq-lab-b.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp" PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
echo 'Erdos 282 squares, Round 2 paired norm, recycling, three-term returns'
date -u
rev=$(git -C "$up" rev-parse HEAD)
echo "Upstream $rev"
test "$rev" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$up" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
sha256sum "$up/FormalConjectures/ErdosProblems/282.lean"
echo "Square reference $(git -C sq-repo rev-parse HEAD)"
ref=(sq-repo/lean/GreedyTransfer.lean proofs/StrictOrbit.lean)
src=(r2/recycling/Reset.lean r2/recycling/Pair.lean proofs/PairTest.lean proofs/OverlapGap.lean proofs/ReturnABC.lean)
sha256sum "${ref[@]}" "${src[@]}" r2/*/*.py verify_r2.sh | tee "$tmp/sources.txt"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' "${ref[@]}" "${src[@]}"; then
  echo 'Forbidden source marker'
  exit 1
fi
echo 'Source scan passed'
python3 r2/comparator/interface.py "$tmp/audit-abc.txt"
# Run the finite checks during the Lean build. Report them in fixed order.
(
python3 -c 'import sys,flint,sympy; assert __debug__; print(sys.version, "python-flint", flint.__version__, "sympy",sympy.__version__)'
for path in paired/strict_check paired/seeds paired/instances triple/check triple/mod3 triple/linear3 triple/search3 recycling/check comparator/power_identity comparator/returns; do
    echo "Replaying r2/$path.py"
    python3 "r2/$path.py" > "$tmp/check.out"
    cmp "r2/$path.log" "$tmp/check.out"
    cat "$tmp/check.out"
done
) > "$tmp/replay.log" 2>&1 &
replay_pid=$!
(cd "$up" && flock "$lock" lake env lean --version)
# Compile the reference dependencies from source in isolation.
for path in "${ref[@]}"; do
    unit=$(basename "$path" .lean)
    cp "$path" "$tmp/$unit.lean"
    echo "Compiling reference $path"
    (cd "$up" && flock "$lock" lake env lean -s 65536 --root="$tmp" -o "$tmp/$unit.olean" "$tmp/$unit.lean")
done
# Compile the original declarations, replacing only the audit commands in temporary copies.
for path in "${src[@]}"; do
    unit=$(basename "$path" .lean)
    echo "Checking $path"
    python3 - "$path" "$tmp" <<'PY'
import re,sys
from pathlib import Path
p=Path(sys.argv[1])
b=Path(sys.argv[2])
s=p.read_text()
ns,=set(re.findall('^namespace (\\S+)$',s,re.M))
names=re.findall(r'^(?:private )?theorem (\S+)',s,re.M)
assert names
target=b/p.name
target.write_text(re.sub(r'^#print axioms .*$', '', s, flags=re.M)+'\n'+
                  ''.join(f'#print axioms {ns}.{n}\n' for n in names))
(b/(p.stem+'.expected')).write_text(''.join(f'{ns}.{n}\n' for n in names))
PY
    if test "$unit" = ReturnABC; then
        echo 'Checking definitional equality with the pinned explicit_abc_bound type by rfl'
        cat "$tmp/audit-abc.txt" >> "$tmp/$unit.lean"
    fi
    (cd "$up" && flock "$lock" lake env lean -s 65536 --root="$tmp" -o "$tmp/$unit.olean" "$tmp/$unit.lean") 2>&1 | tee "$tmp/$unit.audit"
done
python3 - "$tmp" <<'PY'
from pathlib import Path
import re,sys
b=Path(sys.argv[1])
total=0
for e in sorted(b.glob("*.expected")):
    names=e.read_text().splitlines()
    audited=[]
    for line in e.with_suffix('.audit').read_text().splitlines():
        m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        assert m,line
        audited.append(re.sub(r'^_private\.'+re.escape(e.stem)+r'\.\d+\.', '', m[1]))
        if m[2]:
            assert set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'},line
    assert names==audited and len(names)==len(set(names)),(names,audited)
    total+=len(names)
print("PASS",total,"Lean theorem axiom audits in five new modules.")
PY
cat > "$tmp/Targets.lean" <<'LEAN'
import OverlapGap
import Pair
import ReturnABC
/-! # The upstream statement and Round 2 theorem types -/
#check type_of% @Erdos282.erdos_282.variants.sq
#check OMA.PairTest.hit_iff_norm
#check OMA.PairTest.denominator_gap
#check OMA.PairTest.defect_gap
#check OMA.PairTest.forced
#check OMA.PairTest.disproof_of_no_norm
#check OMA.OverlapGap.simultaneous
#check OMA.OverlapGap.shared
#check OMA.OverlapGap.forced_shared
#check OMA.OverlapGap.disproof_of_missing
#check OMA.Reset.sharp
#check OMA.TwoCuts.every_three
#check OMA.ReturnABC.compare_return
LEAN
(cd "$up" && flock "$lock" lake env lean --root="$tmp" "$tmp/Targets.lean")
if ! wait "$replay_pid"; then cat "$tmp/replay.log"; exit 1; fi
cat "$tmp/replay.log"
sha256sum -c "$tmp/sources.txt"
date -u
echo 'PASS. Only the displayed Lean implications and finite replays have been checked. No proof of eventual avoidance, of the comparator, or of the target or its negation. Paper extensions are outside the audit.'
