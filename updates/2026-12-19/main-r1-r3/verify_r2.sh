#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$PWD"
UP=$FORMAL_CONJECTURES_DIR
LOCK=/tmp/math-sprint-lean-build.lock
BUILD=$(mktemp -d)
clean_local_lean_build() {
    for f in "$BUILD"/*.olean "$BUILD"/*.audit "$BUILD"/check-*.txt; do
        if test -f "$f"; then unlink "$f"; fi
    done
    rmdir "$BUILD"
}
trap clean_local_lean_build EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
echo "Erdos 282 squares, Round 2 full local verification"
date -u
echo "Reference repository $(git -C repo-latest rev-parse HEAD)"
echo "Upstream $(git -C "$UP" rev-parse HEAD)"
test "$(git -C "$UP" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$UP" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
(cd "$UP" && flock "$LOCK" lake env lean --version)
python3 --version
python3 -c 'import sympy; print("SymPy",sympy.__version__); assert __debug__'
sha256sum proofs/*.lean | tee "$BUILD/check-sources.txt"
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' proofs/*.lean; then
    echo 'Unexpected proof placeholder or axiom'
    exit 1
fi
echo 'Source scan passed'
python3 experiments/counting/export_lean.py > "$BUILD/check-global.txt"
python3 experiments/counting/export_inert.py > "$BUILD/check-inert.txt"
cmp proofs/Superquadratic.lean "$BUILD/check-global.txt"
cmp proofs/Inert.lean "$BUILD/check-inert.txt"
python3 experiments/r2_inert/export.py > "$BUILD/check-r2-inert.txt"
python3 experiments/r2_inert/export_joint.py > "$BUILD/check-r2-joint.txt"
cmp proofs/R2InertJoint.lean "$BUILD/check-r2-joint.txt"
cmp proofs/R2Inert.lean "$BUILD/check-r2-inert.txt"
echo 'All four generated finite Lean certificates regenerate exactly'
round_two_units=(proofs/R2*.lean)
cd "$UP"
export LEAN_PATH="$BUILD"
for unit in Divisors Checkpoint Uniform Terminal Composite CheckpointStar Counting LinearCertificate Superquadratic Inert "${round_two_units[@]}"; do
    unit="${unit##*/}"
    unit="${unit%.lean}"
    echo "Checking proofs/$unit.lean"
    flock "$LOCK" lake env lean -s 65536 --root="$ROOT/proofs" -o "$BUILD/$unit.olean" "$ROOT/proofs/$unit.lean" 2>&1 | tee "$BUILD/$unit.audit"
done
cd "$ROOT"
sha256sum -c "$BUILD/check-sources.txt"
sha256sum experiments/*.py experiments/*/*.py experiments/*/*.json
python3 - "$BUILD" <<'PY'
from pathlib import Path
import sys,re
expected=[]
seen=[]
source_files=sorted(f for f in Path('proofs').glob('*.lean') if not f.stem.startswith('R3'))
for file in source_files:
    text=file.read_text()
    names=re.findall('^theorem (\\S+)',text,re.M)
    audits=re.findall('^#print axioms (\\S+)',text,re.M)
    assert sorted(names)==sorted(a.split('.')[-1] for a in audits),file
    expected+=audits
    for line in (Path(sys.argv[1])/(file.stem+'.audit')).read_text().splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",line)
        if not match:
            raise AssertionError(line)
        seen.append(match[1])
        if match[2]:
            assert set(match[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
assert sorted(expected)==sorted(seen) and len(seen)==len(set(seen))
print(f'PASS. All {len(seen)} public theorem axiom checks in {len(source_files)} modules use only the allowed standard axioms or none.')
PY
for test in experiments/growing_check.py experiments/counting/check.py experiments/global_check.py experiments/counting/superquadratic.py experiments/counting/sequential.py experiments/reachability/checks.py \
    experiments/r2_inert/check.py experiments/r2_inert/phase.py experiments/r2_inert/joint.py experiments/r2_height/checks.py \
    experiments/r2_global/checks.py experiments/r2_tiling/verify.py; do
    echo "Running $test"
    python3 "$test"
done
date -u
echo 'PASS. Lean theorems and finite replays only. The asymptotic paper arguments and external height theorems are outside this verification.'
