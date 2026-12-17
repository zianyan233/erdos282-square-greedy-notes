"""Check the last-three congruences on actual finite strict greedy endpoints."""
from math import gcd, isqrt
from fractions import Fraction as F
from itertools import product
from collections import Counter

counts=Counter()
for ell in [5,7,11,13,17,19,23,29,31,37,41,43,47,53]:
    inv=[0]+[pow(j,-2,ell) for j in range(1,ell)]
    for size in (2,3):
        for small in product(range(1,ell),repeat=size-1):
            rs=[c for c in range(1,ell) if (inv[c]+sum(inv[i] for i in small))%ell==0]
            assert len(rs)<=2
            if ell%4==3 and size==2: assert not rs
            if not rs or small[0]>3 or (size==3 and small[1]>4):continue
            for c in rs:
                # Lift cofactors into the required residue classes at increasing scales.
                # The recalculated q is allowed to be composite.
                roots=[2]
                for val in small+(c,):
                    last=roots[-1]
                    low=isqrt(last**3)+2
                    roots.append(ell*(val+ell*((max(0,low-ell*val)+ell**2-1)//ell**2)))
                x=F()
                for n in reversed(roots):
                    x+=F(1,n*n)
                    assert F(1,n*n)<=x<F(1,(n-1)**2)
                assert 0<x<F(5,8)
                p,q=x.numerator,x.denominator
                W=sum(pow(n//ell,-2,ell**2) for n in roots[1:])%ell**2
                assert W%ell==0
                if W==0:
                    assert q%ell!=0
                    counts['full cancellation']+=1
                else:
                    assert q%ell==0 and gcd(q//ell,ell)==1
                    assert p%ell==(q//ell)*(W//ell)%ell
                    counts[(size,ell%4)]+=1
assert all(counts[k]>0 for k in [(2,1),(3,1),(3,3),'full cancellation'])
print("Greedy endpoints by (number of multiples, prime mod 4) or full cancellation:",dict(counts))
for s in (2,3):
    weight=sum(F(2,3)**i for i in range(s))
    print("size",s,"weight",weight,"threshold",(s+2)/weight)
assert F(45,19)<F(12,5)<F(27,8)
