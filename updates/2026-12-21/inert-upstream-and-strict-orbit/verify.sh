#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd -- "$(dirname -- "$0")"
ROOT=$PWD
UP=$FORMAL_CONJECTURES_DIR
PIN=9097e2f90e66d2f6244209cb1c07f7120d17ec53
echo "Erdos 282 Square Variant — Lane 2 Verification (InertUpstream & InertStrictOrbit)"
date -u
test "$(git -C "$UP" rev-parse HEAD)" = "$PIN"
git -C "$UP" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
echo "Upstream $PIN"
sha256sum "$UP/FormalConjectures/ErdosProblems/282.lean"
hashes=$(sha256sum proofs/*.lean experiments/*.py verify.sh)
printf '%s\n' "$hashes"
if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' proofs/*.lean; then
    echo "Forbidden keyword detected in proofs/*.lean"
    exit 1
fi
echo "Lean source scan passed (0 sorry, 0 admit, 0 native_decide, 0 custom axiom)"
build=$(mktemp -d "$ROOT/.verify.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
modules=(InertUpstream InertStrictOrbit)
for f in proofs/*.lean; do
    name=$(basename "$f" .lean)
    case " ${modules[*]} " in
        *" $name "*) ;;
        *) modules+=("$name") ;;
    esac
done
for name in "${modules[@]}"; do
    f=proofs/$name.lean
    echo "Checking $f"
    result=$(
        cd "$UP" && flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 65536 --root="$ROOT/proofs" -o "$build/$name.olean" "$ROOT/$f" 2>&1
    ) || { printf '%s\n' "$result"; exit 1; }
    printf '%s\n' "$result"
    timeout 90 python3 -B - "$f" "$result" <<'AUDIT'
from pathlib import Path
import re, sys
source = Path(sys.argv[1]).read_text()
ns, = re.findall(r"^namespace (\w+)$", source, re.M)
theorems = re.findall(r"^(?:theorem|lemma) (\w+)", source, re.M)
expected = [ns + "." + t for t in theorems]
actual = []
normalized_out = re.sub(r",\s*\n\s*", ", ", sys.argv[2])
for line in normalized_out.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    assert m, f"Unexpected Lean output line: {line}"
    actual.append(m[1])
    if m[2]:
        assert set(m[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, line
assert expected and actual == expected, (expected, actual)
print("All", len(theorems), "theorem/lemma axiom audits passed in", ns)
AUDIT
done
timeout 90 python3 -B -c 'import flint, sys; print("Python", sys.version.split()[0], "python-flint", flint.__version__)'
for f in experiments/*.py; do
    echo "Running $f"
    timeout 90 python3 -B -u "$f"
done
sha256sum -c - <<< "$hashes"
date -u
echo "PASS. All Lean 4 modules, axiom audits, and bounded FLINT experiments verified cleanly."
