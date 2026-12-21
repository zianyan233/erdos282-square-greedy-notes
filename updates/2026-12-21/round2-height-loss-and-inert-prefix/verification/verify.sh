#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")/.."
root=$PWD
up=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
lock=/tmp/math-sprint-lean-build.lock
build=$(mktemp -d "$root/.verify.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
date -u
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
git -C "$up" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean lean-toolchain
test "$(cat "$up"/lean-toolchain)" = leanprover/lean4:v4.33.1
echo "Upstream $pin"
flock "$lock" bash -c 'cd "$1" && lake env lean --version' bash "$up"
python3 -B verification/refs.py "$build" > "$build/refs"
python3 -B verification/assemble.py "$build"
mapfile -t refs < "$build/refs"
sha256sum "$up/FormalConjectures/ErdosProblems/282.lean" "${refs[@]}" lean/*.lean \
  verification/*.py verification/verify.sh > "$build/hash"
cat "$build/hash"
echo "Source scan passed. Both generated files are fresh."
for module in Sources Audit; do
    sha256sum < "$build/$module.lean"
    flock "$lock" bash -c 'cd "$1" && lake env lean -DwarningAsError=true -s 65536 --root="$2" -o "$2/$3.olean" "$2/$3.lean"' \
      bash "$up" "$build" "$module" > "$build/$module.log" 2>&1 ||
      { cat "$build/$module.log"; exit 1; }
    cat "$build/$module.log"
done
test ! -s "$build/Sources.log"
python3 -B - "$build" <<'PY'
import re,sys
from pathlib import Path
build=Path(sys.argv[1])
want=(build/"expected").read_text().splitlines()
actual=[]
used=set()
for line in (build/"Audit.log").read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
    assert m, line
    actual.append(m[1])
    if m[2]:
        used.update(m[2].split(", "))
    assert used <= {"propext","Classical.choice","Quot.sound"}, used
assert actual==want and len(actual)>0
print("Checked",len(actual),"local declarations. Axiom union",sorted(used))
import flint,sympy
print("Independent checks with python-flint",flint.__version__,"and SymPy",sympy.__version__)
PY
python3 -B verification/check.py
sha256sum -c --quiet "$build/hash"
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
git -C "$up" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean lean-toolchain
date -u
echo PASS
