#!/usr/bin/env bash
# Run from any directory. Keep the Lean invocations under the shared build lock.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export PYTHONHASHSEED=0
cd "$(dirname "$0")"
upstream=$FORMAL_CONJECTURES_DIR
trap 'code=$?; printf "\nCombined verification exit code %d\n" "$code"' EXIT
echo "Erdős 282 square-greedy research checks"
echo "Working directory $PWD"
echo "Upstream $upstream"
git -C "$upstream" rev-parse HEAD
(
  cd "$upstream"
  sha256sum FormalConjectures/ErdosProblems/282.lean
  flock /tmp/math-sprint-lean-build.lock lake env lean --version
)
python3 -c 'import sys,sympy; print("Python",sys.version,"SymPy",sympy.__version__); assert __debug__'
sha256sum verify.sh proofs/*.lean experiments/*.py global/*.py audit/*.py inverse/*.py
run_check() {
  printf '\n$ %s\n' "$*"
  "$@"
  echo "PASS (exit 0)"
}
check_transcript() {
  local out
  printf '\n$ python3 %s\n' "$1"
  out=$(python3 "$1")
  printf '%s\n' "$out"
  diff -u "$2" <(printf '%s\n' "$out")
  echo "PASS (exit 0, identical to $2)"
}
check_transcript inverse/block_search.py inverse/block_search.out
check_transcript inverse/cubic_check.py inverse/cubic_check.out
check_transcript global/check_counts.py global/check_counts.log
check_transcript audit/check_deletion.py audit/check_deletion.log
run_check python3 experiments/framework_checks.py
run_check python3 experiments/prime_slice.py
run_check python3 experiments/pade.py
run_check python3 experiments/build_pade_lean.py --check
echo
echo 'Lean files import FormalConjectures.ErdosProblems.«282». All Lean runs use flock /tmp/math-sprint-lean-build.lock lake env lean.'
echo 'Each second pass prints the target type and the axioms of every theorem in a temporary copy.'
run_check bash audit/lean.sh
run_check bash audit/check-axioms.sh
run_check bash audit/pair-lean.sh
run_check bash audit/pair-axioms.sh
run_check bash audit/pade-lean.sh
run_check bash audit/pade-axioms.sh
run_check python3 - <<'PY'
from pathlib import Path
import re
count=0
for file,space,log in [('GreedyTransfer','Transfer','axioms'),('PairMod','PairMod','pair-axioms'),('PadeHeight','PadeHeight','pade-axioms')]:
    src=Path(f'proofs/{file}.lean').read_text()
    names={'OMA.'+space+'.'+x for x in re.findall(r'^theorem (\w+)',src,re.M)}
    audit=Path(f'audit/{log}.log').read_text()
    entries=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",audit,re.M)
    assert names and names == {n for n,_ in entries} and len(names)==len(entries)
    for n,ax in entries:
        assert set(ax.split(', ')) <= {'propext','Classical.choice','Quot.sound'},(n,ax)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',re.sub(r'/-.*?-/|--[^\n]*','',src,flags=re.S))
    print(f'{file}.lean: {len(names)} theorem audits passed')
    count+=len(names)
print(f'Total: {count} checked theorems. Only propext, Classical.choice, Quot.sound or subsets.')
PY
echo 'The conditional orbit transfer does not supply an infinite orbit.'
echo 'The asymptotic counts, Mahler arguments, square-class and integral-point estimates are paper proofs. They have no Lean verification here.'
