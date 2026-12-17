#!/usr/bin/env bash
# Exact local re-check. Set R3_PROBE=1 to repeat the two external type probes.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
trap 'code=$?; printf "\nCombined verification exit code %d\n" "$code"' EXIT
echo 'Round 3. Research verdict OPEN_PARTIAL. Paper deductions are outside these tests.'
date -u
python3 --version
python3 -B -c 'import sympy; print("SymPy",sympy.__version__); assert __debug__'
sha256sum verify_r3.sh r3/*/*.py r3/lean/*.sh
for file in r3/core/toys r3/audit/checks r3/height/checks r3/lean/checks; do
    echo "Running python3 -B $file.py"
    out=$(python3 -B "$file.py")
    printf '%s\n' "$out"
    diff -u "$file.out" <(printf '%s\n' "$out")
    echo "PASS. Reproduced $file.out"
done
echo 'Lean verification under flock /tmp/math-sprint-lean-build.lock'
bash r3/lean/verify.sh
if [[ "${R3_PROBE:-0}" == 1 ]]; then
    bash r3/lean/probe.sh
else
    echo 'Recorded comparator interface check from the same session. Set R3_PROBE=1 for a fresh check.'
    cat r3/lean/probe.log
fi
echo 'No proof of either disproof status or of an external theorem is contained in these tests.'
