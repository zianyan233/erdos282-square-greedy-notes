#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
up=${FORMAL_CONJECTURES_DIR:-$FORMAL_CONJECTURES_DIR}
lock=/tmp/math-sprint-lean-build.lock
tmp=$(mktemp -d /tmp/sq-lab-b.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
export LEAN_PATH="$tmp" PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
echo 'Erdos 282 squares, strict recurrence and inverse series'
date -u
rev=$(git -C "$up" rev-parse HEAD)
echo "Upstream $rev"
test "$rev" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$up" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
sha256sum "$up/FormalConjectures/ErdosProblems/282.lean"
echo "Square reference $(git -C sq-repo rev-parse HEAD)"
ref=(sq-repo/lean/GreedyTransfer.lean sq-repo/lean/LocalObstructions.lean)
src=(proofs/StrictOrbit.lean quadratic/PellStep.lean quadratic/PellTail.lean wildcard/HalfIntegral.lean)
sha256sum "${ref[@]}" "${src[@]}" experiments/*.py quadratic/probe.py wildcard/check.py inverse/*.py | tee "$tmp/sources.txt"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' "${ref[@]}" "${src[@]}"; then
  echo 'Forbidden source marker'
  exit 1
fi
echo 'Source scan passed'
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
ns,=re.findall('^namespace (\\S+)$',s,re.M)
names=re.findall(r'^(?:private )?theorem (\S+)',s,re.M)
assert names
target=b/p.name
target.write_text(re.sub(r'^#print axioms .*$', '', s, flags=re.M)+'\n'+
                  ''.join(f'#print axioms {ns}.{n}\n' for n in names))
(b/(p.stem+'.expected')).write_text(''.join(f'{ns}.{n}\n' for n in names))
PY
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
print("PASS",total,"Lean theorem axiom audits in four new modules.")
PY
cat > "$tmp/Targets.lean" <<'LEAN'
import StrictOrbit
import PellTail
import HalfIntegral
/-! # Types of the upstream target and the main verified results -/
#check type_of% @Erdos282.erdos_282.variants.sq
#check OMA.StrictOrbit.disproof_of_eventual_gcd
#check OMA.StrictOrbit.disproof_of_either_test
#check OMA.StrictOrbit.seed_positive
#check OMA.StrictOrbit.frequent_joint
#check OMA.StrictOrbit.disproof_of_overlap
#check OMA.StrictOrbit.frequent_overlap
#check OMA.PellExtension.squareclass_approximants
#check OMA.HalfIntegral.escape
LEAN
(cd "$up" && flock "$lock" lake env lean --root="$tmp" "$tmp/Targets.lean")
python3 -c 'import sys,flint; assert __debug__; print(sys.version, "python-flint", flint.__version__)'
for path in experiments/strict experiments/endpoint experiments/three_states wildcard/check inverse/check inverse/cluster inverse/formal; do
    echo "Running $path.py"
    python3 "$path.py" > "$tmp/check.out"
    if test -e "$path.log"; then cmp "$path.log" "$tmp/check.out"; fi
    if test "$path" = inverse/formal; then grep ^summary "$tmp/check.out"; else cat "$tmp/check.out"; fi
done
echo "Running quadratic/probe.py in a temporary directory"
cp quadratic/probe.py "$tmp/probe.py"
uv run --no-project --with gmpy2==2.3.2 python "$tmp/probe.py" | tee "$tmp/probe.log"
cmp "$tmp/probe.log" quadratic/probe.log
cmp "$tmp/orbits.csv" quadratic/orbits.csv
sha256sum -c "$tmp/sources.txt"
date -u
echo 'PASS. Lean implications and finite checks only. No infinite gcd bound or unconditional resolution has been proved. Paper arguments are outside this audit.'
