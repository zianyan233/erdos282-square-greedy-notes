#!/usr/bin/env bash
# Optional interface-only probe. Fetches two hash-pinned comparator files.
# Checks the Lean proposition types, no axiom or external proof is imported.
set -euo pipefail
base=$(realpath "$(dirname "$0")/../..")
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
rev=d8a83e95f2784780115951f4e26343f0de305676
cd $FORMAL_CONJECTURES_DIR
{
  echo "Comparator type probe at $rev. Signature checks only."
  git rev-parse HEAD
  cat lean-toolchain
  for ref in SharpHigherABC TruncatedVojta; do
    curl -fsSL --retry 2 --max-time 25 --max-filesize 100000 \
       "https://raw.githubusercontent.com/openai/math/$rev/lean/ComparatorChallenges/$ref.lean" \
       -o "$work/$ref.lean"
    python3 - "$work" "$ref" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys,re
base,ref=Path(sys.argv[1]),sys.argv[2]
name,digest={
 'SharpHigherABC':('sharp_higher_abc','7be493e05e8b2224ef672cb71fcb61e55343137a2ecf2f648333ece9fe5c5eef'),
 'TruncatedVojta':('truncated_height_inequality','03c54718f7ad5247f78a469b6d5a79346bc9f889d21427e86c32ffe1a0df5ab1')
}[ref]
src=(base/(ref+'.lean')).read_bytes()
assert len(src) < 100000 and sha256(src).hexdigest()==digest
print(ref,len(src),'bytes',digest)
s=src.decode()
s=s[:s.index(':= by\n  sorry')].replace('public import Mathlib',
            'public import Mathlib\npublic import FormalConjectures.ErdosProblems.«282»')
s=s.replace('theorem '+name+' :','def '+name+'_spec : Prop :=')
if ref=='TruncatedVojta':
    print('Upstream library adaptation: PresheafOfModules.Derivation and distinct notation for category composition.')
    s=s.replace('PresheafOfModulesOfCommRing.Derivation','PresheafOfModules.Derivation')
    ns='namespace OAI.NumberTheory.Vojta'
    s=s.replace(' ≫ ',' ≫ₘ ').replace(ns,ns+'\n\nlocal infixr:80 " ≫ₘ " => CategoryTheory.CategoryStruct.comp')
assert not re.search(r'\b(axiom|sorry|admit|native_decide)\b',s)
(base/(ref+'Probe.lean')).write_text(s+'\n#check '+name+'_spec\n#print axioms '+name+'_spec\n')
PY
    flock /tmp/math-sprint-lean-build.lock lake env lean "$work/${ref}Probe.lean"
  done
  echo 'PASS. Both proposition definitions typechecked. This does not verify either external theorem.'
} | tee "$base/r3/lean/probe.log"
