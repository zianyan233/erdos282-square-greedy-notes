"""Generate a single local compilation unit in the original dependency order."""
from pathlib import Path
import re
import sys

dest = Path(sys.argv[1])
sources = {p.stem: p for p in Path("lean").glob("*.lean")}
parts = ["import Sources\n/-! Local four-root and strict-orbit theorems. -/\n"]
seen = {"Sources"}
names = []
for stem in "Pade Recovery Four Blocks BoundaryLaw HeightLoss Menu Uniform Inert NoFast Trial Lift".split():
    p = sources.pop(stem)
    code = p.read_text()
    imports = re.findall(r"^import (\w+)$", code, re.M)
    assert imports and all(s in seen for s in imports), p
    seen.add(stem)
    assert not re.search(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by|extern)\b", code)
    ns, = re.findall(r"^namespace (\w+)$", code, re.M)
    decls = re.findall(r"^(?:theorem|lemma|def|structure|abbrev) ([\w.]+)", code, re.M)
    names.extend(ns + "." + d for d in decls)
    parts.append("\nsection\n" + re.sub(r"^import \w+\n", "", code, flags=re.M).replace("/-!", "/-") + "\nend\n")
    print(f"{p}  {len(decls)} declarations")
assert not sources and names and len(names) == len(set(names))
parts.extend("#print axioms " + name + "\n" for name in names)
(dest/"expected").write_text("\n".join(names)+"\n")
(dest/"Audit.lean").write_text("".join(parts))
