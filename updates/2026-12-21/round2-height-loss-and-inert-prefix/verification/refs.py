from pathlib import Path
import sys,re
build=Path(sys.argv[1])
base=Path('<PRIOR_WORK_ROOT>')
parts=['import FormalConjectures.ErdosProblems.«282»\nimport Mathlib\n/-! Read-only reference proofs in isolated sections. -/\n']
for lane, names in [
 ('wsl-codex-core-sq-20261220', 'Height Gap Orbit Block Cubic Boundary Adjacent'),
 ('wsl-gemini-20261221-lane4-sq-cubic-rational','Projective Pull Heights Quartic Charts Multi Rates Split Reduction'),
 ('wsl-gemini-20261221-lane5-sq-disproof-inert','InertUpstream InertStrictOrbit')]:
 for name in names.split():
  f=base/lane/'proofs'/(name+'.lean')
  print(f)
  source=f.read_text().replace('/-!', '/-')
  assert not re.search(r'\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',source)
  parts+=['\nsection\n',re.sub('^(?:import |#print axioms ).*\n','',source,flags=re.M),'\nend\n']
(build/'Sources.lean').write_text(''.join(parts))
