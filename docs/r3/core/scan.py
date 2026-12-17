"""Exact finite scans for the relaxed condition on terminal sums."""
from collections import Counter
from math import gcd, isqrt
from fractions import Fraction as F


def scan(nmax=12):
    counts = Counter()
    by_n = {}
    examples = {}
    for n in range(4, nmax + 1):
        lim = 2*n**4
        c = Counter()
        for a in range(1,(lim-1)//((n-1)**2)+1):
            for b in range(a*(n-1)**2+1,min(a*n*n-1,lim)+1):
                if gcd(a,b)!=1: continue
                r,s = a*n*n-b,b*n*n
                c[-1] += 1
                roots = [n]
                for k in range(1,8):
                    x=isqrt((s-1)//r)+1
                    assert x>roots[-1] and 4*x*x>=roots[-1]**3
                    roots.append(x)
                    r=r*x*x-s
                    if not r:
                        c[k]+=1
                        examples[k]=a,b,tuple(roots)
                        break
                    s=s*x*x
        by_n[n]=dict(c)
        counts.update(c)
    if nmax==12:
        assert [counts[j] for j in [-1,1,2,3,4,5,6,7]]==[1788161,170,313,206,72,12,2,0]
    print('Scan totals, -1 indicates all reduced rationals:',dict(counts))
    print('Counts by n0 and k:',by_n)
    for k, (a,b,roots) in examples.items():
        assert F(a,b)==sum(F(1,x*x) for x in roots)
        print(f'k={k} last example: {a}/{b}, roots {roots}')


if __name__=='__main__': scan()
