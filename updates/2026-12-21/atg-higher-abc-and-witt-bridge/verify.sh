#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$PWD
up=$FORMAL_CONJECTURES_DIR
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
build=$(mktemp -d "$root/.verify.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
modules=(
  ref-lane5-inert/proofs/{InertUpstream,InertStrictOrbit}
  ref-core-sq/proofs/{Departure,Inert}
  ref-synthesis-sq/proofs/{TerminalLCM,SlopePacking,BlockNorm,FirstCut}
  proofs/{Window,Pair,PellWitness,Witt,Spectral,Wronskian,Upstream,Sparse}
)
sources=("${modules[@]/%/.lean}")
printf '%s\n' 'Square greedy, forward windows and local jets'
date -u
test "$(git -C "$up" rev-parse HEAD)" = "$pin"
git -C "$up" diff --exit-code HEAD -- FormalConjectures/ErdosProblems/282.lean
echo "Upstream $pin"
sha256sum "$up/FormalConjectures/ErdosProblems/282.lean"
diff -u <(printf '%s\n' "${sources[@]}" | grep '^proofs/' | sort) \
  <(find proofs -type f -name '*.lean' | sort)
sha256sum "${sources[@]}" verify.sh experiments/*.py | tee "$build/hash"
if grep -nE '\b(sorry|admit|native_decide|sorryAx|axiom|unsafe|implemented_by)\b' "${sources[@]}"; then
  echo 'Rejected proof declaration'
  exit 1
fi
echo 'Source scan passed. 0 sorry, 0 admit, 0 native_decide, 0 custom axioms.'
python3 -B - "$build" "${sources[@]}" <<'PY'
from pathlib import Path
import re, sys
dst = Path(sys.argv[1])
paths = [Path(p) for p in sys.argv[2:]]
decls = []
for p in paths:
    source = p.read_text()
    ns, = re.findall(r"^namespace ([\w.]+)$", source, re.M)
    names = re.findall(r"^(?:theorem|lemma|def|inductive|abbrev) (\w+)", source, re.M)
    assert names, p
    decls.extend(ns + "." + name for name in names)
assert len(set(decls)) == len(decls)
audit = [f"import {p.stem}" for p in paths]
audit += ["", "/-! # Kernel dependency report -/"]
audit.extend("#print axioms " + name for name in decls)
(dst / "Audit.lean").write_text("\n".join(audit)+"\n")
PY
run_lean() (
  cd "$up"
  flock /tmp/math-sprint-lean-build.lock lake env lean -DwarningAsError=true -s 65536 "$@"
)
for src in "${sources[@]}"; do
  module=$(basename "$src" .lean)
  echo "Checking $src"
  run_lean --root="$root/${src%/*}" -o "$build/$module.olean" "$root/$src" >"$build/$module.check" 2>&1 ||
    { cat "$build/$module.check"; exit 1; }
  # Some read-only references have their own dependency reports.
  if grep -vE "^'[^']+' (depends on axioms: \\[[^]]*\\]|does not depend on any axioms)$" "$build/$module.check"; then
    echo "Unexpected diagnostics in $src"
    exit 1
  fi
done
run_lean --root="$build" "$build/Audit.lean" 2>&1 | tee "$build/audit.out"
python3 -B - "$build" <<'PY'
from pathlib import Path
import re, sys
dst = Path(sys.argv[1])
names = re.findall(r"^#print axioms (\S+)", (dst/"Audit.lean").read_text(), re.M)
deps = set()
actual = []
for line in (dst/"audit.out").read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    assert match, line
    actual.append(match[1])
    if match[2]:
        deps.update(match[2].split(", "))
assert names and sorted(actual) == sorted(names), (set(names)-set(actual), set(actual)-set(names))
assert deps <= {"propext","Classical.choice","Quot.sound"}, deps
local = sum(name.startswith(("SqWindow.", "SqPair.", "SqPellWitness.", "SqWitt.", "SqSpectral.",
                            "SqWronskian.", "SqCertificate.", "SqSparse.")) for name in actual)
print(f'Checked {len(actual)} declarations including {local} local. Dependencies {sorted(deps)}.')
PY
python3 -B experiments/check.py
sha256sum -c "$build/hash"
date -u
echo 'PASS. No Lean warnings. All dependency audits and bounded checks passed.'
