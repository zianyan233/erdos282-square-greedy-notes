#!/usr/bin/env bash
# Reproduce the finite checks, symbolic arithmetic and local Lean axiom audit.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
trap 'code=$?; printf "\nCombined verification exit code %d\n" "$code"' EXIT
echo 'Erdős 282 square-greedy research checks, Round 2'
echo "Working directory $PWD"
upstream=$FORMAL_CONJECTURES_DIR
(
  cd "$upstream"
  flock /tmp/math-sprint-lean-build.lock lake env lean --version
)
g++ --version | head -1
python3 - <<'PY'
import sys,sympy,pymupdf
assert __debug__
print('Python',sys.version,'SymPy',sympy.__version__,'PyMuPDF',pymupdf.__version__)
for name,n in [('atg',104),('sim-adelic',162),('spec-height',207)]:
    with pymupdf.open('atg-ref/'+name+'.pdf') as doc:
        assert len(doc)==n
        title=doc[0].get_text().split('OpenAI')[0].strip().replace('\n',' ')
        print(name,len(doc),'pages.',title)
PY
echo 'External papers identified only. No verification of external ATG or Vojta results by this script.'
sha256sum atg-ref/{atg,sim-adelic,spec-height}.pdf
sha256sum verify_r2.sh proofs/PrimeSlice.lean r2/*/{*.py,*.sh} r2/experiments/orbits.{cpp,csv} r2/polynomial/*.out
run_check() {
  printf '\n$ %s\n' "$*"
  "$@"
  echo 'PASS (exit 0)'
}
check_transcript() {
  local reference=$1 out
  shift
  printf '\n$ %s\n' "$*"
  out=$("$@")
  printf '%s\n' "$out"
  diff -u "$reference" <(printf '%s\n' "$out")
  echo "PASS (exit 0, identical to $reference)"
}
run_check python3 r2/audit/checks.py
run_check python3 r2/slices/checks.py
check_transcript r2/polynomial/checks.out python3 r2/polynomial/checks.py
check_transcript r2/polynomial/sparse_check.out python3 r2/polynomial/sparse_check.py
check_transcript r2/polynomial/density_check.out python3 r2/polynomial/density_check.py
check_transcript r2/experiments/orbits.csv bash r2/experiments/orbits.sh
run_check python3 r2/experiments/checks.py
run_check bash r2/audit/verify.sh
echo 'Scope of Lean check: proofs/PrimeSlice.lean. No formal claim on the unrestricted conjecture.'
