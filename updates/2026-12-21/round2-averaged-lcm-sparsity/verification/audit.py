"""Generate and check the dependency report for all handwritten declarations."""
from pathlib import Path
import re
import sys

mode, build, *sources = sys.argv[1:]
dest = Path(build)
names = []
proofs = []
for source in sources:
    src = Path(source)
    body = src.read_text()
    ns, = re.findall(r'^namespace ([\w.]+)$', body, re.M)
    declarations = re.findall(r'^(theorem|lemma|def|inductive|abbrev) ([\w\x27]+)', body, re.M)
    if not declarations:
        raise SystemExit(f"no declarations in {src}")
    for kind, name in declarations:
        names.append(ns + "." + name)
        if kind in ('theorem', 'lemma'):
            proofs.append(names[-1])
if len(names) != len(set(names)):
    raise SystemExit('duplicate declaration')
if mode == "prepare":
    imports = ["import " + Path(src).stem for src in sources]
    commands = ["#print axioms " + name for name in names]
    (dest / "Audit.lean").write_text("\n".join(imports + ["", "/-! Kernel dependency audit. -/"] + commands) + "\n")
elif mode == "check":
    seen, deps = [], set()
    for line in (dest / "report.txt").read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if not match:
            raise SystemExit(f"unexpected output {line}")
        seen.append(match[1])
        if match[2]:
            deps.update(match[2].split(", "))
    if sorted(names) != sorted(seen):
        raise SystemExit(f"mismatched names {set(names) ^ set(seen)}")
    if deps - {'propext', 'Classical.choice', 'Quot.sound'}:
        raise SystemExit(f"unexpected dependencies {deps}")
    print("Allowed dependencies only", sorted(deps))
    print("Declarations checked",len(seen),"including",sum(n.startswith('SqAmplify.') for n in names),
          "local declarations and",sum(n.startswith('SqAmplify.') for n in proofs),"local proofs")
else:
    raise SystemExit("unknown mode")
