#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
project="${FORMAL_CONJECTURES:-$FORMAL_CONJECTURES_DIR}"
commit=9097e2f90e66d2f6244209cb1c07f7120d17ec53
target=FormalConjectures/ErdosProblems/282.lean
printf 'Lab C reproducibility check\n'
date -u
printf 'Formal Conjectures project %s\n' "$project"
git -C "$project" rev-parse HEAD
test "$(git -C "$project" rev-parse HEAD)" = "$commit"
git -C "$project" diff --exit-code "$commit" -- "$target"
cat "$project/lean-toolchain"
sha256sum "$project/$target" verify.sh audit/lean.py
find proofs experiments -type f \( -name '*.lean' -o -name '*.py' \) -print0 | sort -z | xargs -0 sha256sum
python3 -B audit/lean.py "$project"
python3 -B -c 'import sys, sympy; print(sys.version, "SymPy",sympy.__version__)'
for script in experiments/analytic/check_moment.py experiments/analytic/check_transfer.py \
              experiments/atg/check.py experiments/contrarian/check.py \
              experiments/check_gap.py experiments/pellprobe.py; do
    printf '\n$ python3 -B %s\n' "$script"
    python3 -B "$script"
done
echo 'PASS for the listed Lean declarations and finite tests. No verification of a disproof or of the asymptotic paper arguments.'
