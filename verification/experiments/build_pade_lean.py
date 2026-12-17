"""Rebuild the polynomial declarations only. Proofs remain checked by Lean's kernel."""
from pathlib import Path
import contextlib, io, sys
with contextlib.redirect_stdout(io.StringIO()):
    from pade import A,B,P,lower,table
base=Path(__file__).resolve().parent.parent
file=base/'proofs/PadeHeight.lean'
start='-- BEGIN generated certificate data'
end='-- END generated certificate data'
def vec(v):
    return '!['+', '.join(map(str,v))+']'
def array(name,C):
    return f'def {name} : Fin 6 → Fin 6 → ℤ :=\n  !['+',\n    '.join(vec(row) for row in table(C))+']\n'
def polys(name,terms):
    terms=list(terms)
    expr=' +\n    '.join(f'({t} : ℚ) * u^{i} * v^{j}' for i,j,t in terms)
    return f'def {name} (u v : ℚ) : ℚ :=\n  '+expr+'\n'
def bounds(name,terms):
    terms=list(terms)
    total=sum(abs(int(c)) for i,j,c in terms)
    def proof(ts):
        if len(ts)==1:
            i,j,c=ts[0]
            return f'(mono_bound hu hv ({c} : ℚ) {i} {j})'
        return f'(sum_bound {proof(ts[:-1])}\n    {proof(ts[-1:])})'
    return f"""theorem {name}_bound {{u v : ℚ}} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |{name} u v| ≤ {total} := by
  have h := {proof(terms)}
  unfold {name}
  convert h using 1
  norm_num
"""
def parse(C):
    return [(i,j,int(c)) for (i,j),c in C.terms()]
def expand(name,X):
    return f"""theorem {name}_eq (u v : ℚ) : ev {X} u v = {name} u v := by
  norm_num [ev, {X}, {name}, Fin.sum_univ_succ]
  ring
"""
pieces=[start,array('matA',A),array('matB',B),polys('aa',parse(A)),polys('bb',parse(B)),
        expand('aa','matA'),expand('bb','matB'),bounds('bb',parse(B))]
remainders=[[],[],[]]
for i,j,k in parse(P):
    if (i,j) in lower:
        continue
    if i>=7 and j>=8: remainders[0].append((i-7,j-8,k))
    elif i>=6 and j>=9: remainders[1].append((i-6,j-9,k))
    else:
        assert i>=5 and j>=10
        remainders[2].append((i-5,j-10,k))
for R,name in zip(remainders,['partC','partH','partI']):
    pieces+=[polys(name,R),bounds(name,R)]
generated='\n'.join(pieces+[end])
s=file.read_text()
if start in s:
    s=s[:s.index(start)]+generated+s[s.index(end)+len(end):]
else:
    s+='\n'+generated+'\n'
if '--check' in sys.argv:
    assert file.read_text()==s
    print("Padé Lean coefficient arrays, polynomial expansion data and estimates match the exact search.")
else:
    file.write_text(s)
