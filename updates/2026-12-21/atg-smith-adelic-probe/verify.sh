#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT=$PWD
UP=$FORMAL_CONJECTURES_DIR
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
OUT=$(mktemp -d "$ROOT/.verify.XXXXXXXX")
trap 'rm -rf -- "$OUT"' EXIT
units=(SimAdelicMatrix PlacedPricing GreedyTrace BlockGain OrbitProbe Normalization WholeWord GridPricing SupportPrice SupportCount RankSupport OutsideMass SmithLayers)
echo "Integral comparison and square-greedy probes"
echo "Upstream $(git -C "$UP" rev-parse HEAD)"
date -u
(cd "$UP" && flock /tmp/math-sprint-lean-build.lock lake env lean --version) | tee "$OUT/version"
grep -q 'version 4.33.1' "$OUT/version"
python3 --version
sha256sum proofs/*.lean experiments/*.py verify.sh | tee "$OUT/sources"
diff -u <(printf '%s.lean\n' "${units[@]}" | sort) <(find proofs -type f -name '*.lean' -printf '%f\n' | sort)
if grep -nE '\b(sorry|sorryAx|admit|native_decide|axiom|unsafe|implemented_by|extern)\b' proofs/*.lean; then
  echo "Forbidden declaration or proof token" >&2
  exit 1
fi
echo "Proof source scan passed"
printf 'import %s\n' "${units[@]}" > "$OUT/Audit.lean"
echo '/-! # Local declaration dependency audit -/' >> "$OUT/Audit.lean"
for name in "${units[@]}"; do
  awk '/^namespace /{ns=$2} ns && /^(theorem|lemma|def|inductive|structure) /{print "#print axioms " ns "." $2}' \
    "proofs/$name.lean" >> "$OUT/Audit.lean"
done
(
  cd "$UP"
  export LEAN_PATH="$OUT"
  for name in "${units[@]}"; do
    echo "Checking proofs/$name.lean"
    flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 65536 \
      --root="$ROOT/proofs" -o "$OUT/$name.olean" "$ROOT/proofs/$name.lean" 2>&1 | tee "$OUT/$name.check"
    test ! -s "$OUT/$name.check"
  done
  flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 65536 \
    --root="$OUT" "$OUT/Audit.lean" 2>&1 | tee "$OUT/audit.log"
)
python3 - "$OUT" <<'PY'
from pathlib import Path
import re
import sys
out = Path(sys.argv[1])
expected = re.findall(r'^#print axioms (\S+)', (out/'Audit.lean').read_text(), re.M)
actual = []
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in (out/'audit.log').read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    assert m, line
    actual.append(m[1])
    if m[2]:
        assert set(m[2].split(', ')) <= allowed, line
assert actual and sorted(expected) == sorted(actual) and len(set(actual)) == len(actual)
nt = sum(len(re.findall(r'^theorem ', p.read_text(), re.M)) for p in Path('proofs').glob('*.lean'))
print(f'PASS. Audited {len(actual)} declarations including {nt} theorems. Standard axioms only or none.')
PY
python3 -B experiments/probes.py
sha256sum -c "$OUT/sources"
date -u
echo "PASS. Lean proofs, dependency audit, and finite probes. Asymptotic arguments are on paper."
