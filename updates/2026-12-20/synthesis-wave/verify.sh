#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
UP=$FORMAL_CONJECTURES_DIR
LOCK=/tmp/math-sprint-lean-build.lock
OUT=$(mktemp -d)
trap 'rm -rf -- "$OUT"' EXIT
unset PYTHONOPTIMIZE
export PATH="$HOME/.elan/bin:$PATH"
# Kernel reduction of the unreduced products in the two exact orbit proofs.
export LEAN_NAT_MAX_SIZE=2000000000
echo "LEAN_NAT_MAX_SIZE=$LEAN_NAT_MAX_SIZE"
export PYTHONDONTWRITEBYTECODE=1
units=(TerminalLCM InertDebt DebtOverlap GreedyDebt ResidueDebt DebtBridge Dyadic DebtGate Disclosure Passage FinalFive BurnRoute TripleDebt Triple Fiber FiberFamily OrbitCheck OrbitTail HalfBurn PowerBurn SlopePacking BlockNorm ShareCosts FirstCut)
echo "Greedy reciprocal squares | local verification"
date -u
echo "Upstream $(git -C "$UP" rev-parse HEAD)"
test "$(git -C "$UP" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$UP" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
(cd "$UP" && flock "$LOCK" lake env lean --version)
python3 --version
python3 -c 'import flint; print("python-flint", flint.__version__, "FLINT", flint.__FLINT_VERSION__); assert __debug__'
sha256sum proofs/*.lean counting/*.py orbits/*.py experiments/*.py verify.sh | tee "$OUT/sources"
if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' proofs/*.lean; then
    echo 'Unexpected proof placeholder, axiom or unsafe declaration'
    exit 1
fi
echo 'Proof source scan passed.'
diff -u <(printf '%s.lean\n' "${units[@]}" | sort) <(find proofs -name '*.lean' -printf '%f\n' | sort)
if [[ ${1:-} == --final5 ]]; then units=(TerminalLCM InertDebt DebtOverlap FinalFive); fi
if [[ ${1:-} == --sharing ]]; then units=(TerminalLCM SlopePacking BlockNorm ShareCosts FirstCut); fi
(
    cd "$UP"
    export LEAN_PATH="$OUT"
    printf 'import %s\n' "${units[@]}" > "$OUT/Audit.lean"
    printf '\n/-! # Theorem dependency audit -/\n' >> "$OUT/Audit.lean"
    for unit in "${units[@]}"; do
        echo "Checking proofs/$unit.lean"
        flock "$LOCK" lake env lean -s 65536 --root="$ROOT/proofs" \
          -o "$OUT/$unit.olean" "$ROOT/proofs/$unit.lean" 2>&1 | tee "$OUT/$unit.check"
        test ! -s "$OUT/$unit.check"
        awk -v ns="OMA.$unit" '/^theorem /{print "#print axioms " ns "." $2}' \
          "$ROOT/proofs/$unit.lean" >> "$OUT/Audit.lean"
    done
    flock "$LOCK" lake env lean -s 65536 --root="$OUT" "$OUT/Audit.lean" 2>&1 | tee "$OUT/audit.log"
)
python3 - "$OUT" <<'PY'
from pathlib import Path
import re,sys
out=Path(sys.argv[1])
expected=re.findall(r'^#print axioms (\S+)', (out/'Audit.lean').read_text(), re.M)
actual=[]
for line in (out/'audit.log').read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    assert m, line
    actual.append(m[1])
    if m[2]:
        assert set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, line
assert expected and sorted(actual)==sorted(expected) and len(set(actual))==len(actual)
print(f'PASS. Standard axioms or none in all {len(actual)} theorems from {len(list(out.glob("*.check")))} local modules.')
PY
if [[ ${1:-} == --sharing ]]; then
    python3 -B experiments/sharing.py
    python3 -B experiments/first_cut.py
    sha256sum -c "$OUT/sources"
    date -u
    echo "PASS. Block counting lemmas and finite checks. The ordering argument and asymptotics are on paper."
    exit 0
fi
python3 -B experiments/final5.py
if [[ ${1:-} == --final5 ]]; then
    sha256sum -c "$OUT/sources"
    date -u
    echo "PASS. FinalFive and its dependencies, exact finite checks. The analytic count is on paper."
    exit 0
fi
python3 -B experiments/burn.py
python3 -B experiments/sharing.py
python3 -B experiments/first_cut.py
echo 'Checking counting identities and examples'
python3 -B counting/check.py | tee "$OUT/check.log"
cmp "$OUT/check.log" counting/check.log
python3 -B experiments/disclosure.py
echo 'Checking the two strict orbits and regenerating both cut ledgers'
cp orbits/*.py "$OUT/"
python3 -B "$OUT/replay.py" | tee "$OUT/replay.log"
python3 -B "$OUT/checks.py" | tee "$OUT/checks.log"
echo 'Replaying the extended prefixes, the pair and the preceding cut'
python3 -B -u "$OUT/burn.py" | tee "$OUT/burn.log"
for name in half.csv power87.csv checks.log replay.log burn.log half_burn.csv power87_burn.csv; do
    cmp "orbits/$name" "$OUT/$name"
    echo "Matched orbits/$name"
done
sha256sum -c "$OUT/sources"
date -u
echo 'PASS. Verification covers local Lean proofs and finite replays. Asymptotics and nontermination are outside this audit.'
