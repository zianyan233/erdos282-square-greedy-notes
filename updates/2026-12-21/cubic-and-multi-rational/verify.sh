#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
ROOT=$PWD
UP=$FORMAL_CONJECTURES_DIR
PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$UP" rev-parse HEAD)" = "$PIN"
echo "Reciprocal square block and orbit obstructions"
date -u
echo "Upstream $PIN"
sha256sum "$UP/FormalConjectures/ErdosProblems/282.lean"
echo "Reference inputs and provided object files"
for name in Height Gap Orbit Block Cubic Boundary Adjacent Elimination Quintic ThreeFive; do
    sha256sum "ref-core-sq/proofs/$name.lean" ".olean_cache/$name.olean"
done
hashes=$(sha256sum proofs/*.lean verify.sh)
printf '%s\n' "$hashes"
if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' proofs/*.lean; then
    exit 1
fi
echo "Lean source scan passed"
build=$(mktemp -d "$ROOT/.verify.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT

# One Lean invocation keeps the shared build lock for just one Mathlib import.
# The temporary source contains every local declaration, in import order.
python3 -B - "$build" <<'BUILD'
from pathlib import Path
import re, sys
build = Path(sys.argv[1])
sources = {p.stem: p.read_text() for p in Path("proofs").glob("*.lean")}
base = ["Adjacent", "Orbit", "ThreeFive"]
seen = set(base)
parts = ["import " + name + "\n" for name in base]
expected = []
def visit(name):
    if name in seen:
        return
    source = sources[name]
    for dep in re.findall(r"^import (\w+)$", source, re.M):
        visit(dep)
    seen.add(name)
    ns, = re.findall(r"^namespace (\w+)$", source, re.M)
    names = [ns + "." + t for t in re.findall(r"^(?:theorem|lemma) ([\w.]+)", source, re.M)]
    assert names and names == re.findall(r"^#print axioms ([\w.]+)$",source,re.M), name
    expected.extend(names)
    print(f"Checking proofs/{name}.lean with {len(names)} theorem audits")
    parts.extend(["\n-- " + name + ".lean\n", re.sub(r"^import \w+\n", "", source, flags=re.M)])
for name in sorted(sources):
    visit(name)
assert len(seen) == len(base) + len(sources)
assert len(expected) == len(set(expected))
(build/"Audit.lean").write_text("".join(parts))
(build/"expected").write_text("\n".join(expected))
BUILD
sha256sum < "$build/Audit.lean"
export LEAN_PATH="$ROOT/.olean_cache"
(
    cd $FORMAL_CONJECTURES_DIR &&
    flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 65536 --root="$build" "$build/Audit.lean"
) 2>&1 | tee "$build/result"
python3 -B - "$build" <<'AUDIT'
from pathlib import Path
import re, sys
build = Path(sys.argv[1])
expected = (build/"expected").read_text().splitlines()
actual, used = [], set()
for line in (build/"result").read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    assert m, line
    actual.append(m[1])
    if m[2]:
        used.update(m[2].split(", "))
        assert used <= {"propext", "Classical.choice", "Quot.sound"}, line
assert actual == expected, (expected, actual)
print("Passed all", len(actual), "theorem audits")
print("Axiom union", sorted(used))
AUDIT
sha256sum -c - <<< "$hashes"
date -u
echo "Verification passed"
