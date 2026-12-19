"""Regression checks for the unreduced, translated-grid argument.

All examples use exact rational arithmetic, including the shifts.
They check the local encoding, not the asymptotic bound.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter


def prime_part(n, support):
    out = 1
    while (d := gcd(n, support)) != 1:
        n //= d
        out *= d
    return out


def factors(n):
    d = 2
    while d*d <= n:
        while n%d == 0:
            yield d
            n //= d
        d += 1
    if n>1:
        yield n


def examine(b, shift, roots):
    H0 = (b*shift).denominator
    R0 = (b*shift).numerator
    P = shift+sum((Q(1,x*x) for x in roots),Q(0))
    R,H = (b*P).as_integer_ratio()
    B = b*H
    support = 2*b*shift.denominator
    multiplicities = Counter(factors(prod(roots)))
    w = [prod(p for p in factors(x) if support%p and multiplicities[p]==1) for x in roots]
    V = prod(roots)//prod(w)
    assert H % prod(w)**2 == 0
    Hs = H//prod(w)**2
    assert (shift.denominator*V*V)%Hs==0
    small = set()
    for n in range(1,isqrt(b)+1):
        g = gcd(n*n,B)
        c = gcd(n*n,b)
        v = n*n//c
        e,u = n*n//g,B//g
        h = [gcd(n,x) for x in w]
        hs = prod(h)
        gs = g//(hs*hs)
        assert g==gs*hs*hs and (c*Hs)%gs==0 and gs%c==0
        mb=prime_part(n//hs,support)
        assert (mb*mb*V*V)%gs==0
        # The pre-step a lies in the open interval determined by this root
        # in the ordinary rule. We allow a bounded number of skipped roots.
        a0 = (R*n*n+B)//(H*n*n)+1
        for a in range(max(1,a0), min(b+1,a0+5)):
            A = a*H-R
            D = A*e-u
            assert D>0 and (V*V*gcd(a*H0-R0,b))%gcd(A,B)==0
            if (B*e)%D:
                continue
            assert B%D==0 and (g*gcd(A,B))%D==0
            assert A*n*n == B+g*D
            counts['hits']+=1
            if gcd(A,B)>1: counts['unreduced']+=1
            if c>1: counts['noncoprime']+=1
            if g*D*b<=H*c and v*v>b:
                small.add((n,a))
                counts['small']+=1
            rest=D
            for x,y,j in zip(roots,w,h):
                vi=x//y
                ui=y//j
                Di=gcd(D,j*j)
                rest//=Di
                assert (vi*vi*D+b*Hs*(prod(w)//y)**2*e)%(ui*ui)==0
                assert ((vi*ui)**2+(n//j)**2)%Di==0
                if Di>1: counts['shared']+=1
            assert gs*gcd(A,B)%rest==0
    assert len(small)<=1


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to run the checks.')
    counts=Counter()
    for b in [12,16,18,20,25,27,29,36,45,64,72,81,97,108,120,144,196,225,243,256,360]:
        for shift in [Q(0),Q(1,18),Q(7,1053),Q(1,b**2),Q(b-1,2*b)]:
            for roots in [(),*((i,) for i in range(2,21)),*combinations(range(2,14),2)]:
                examine(b,shift,roots)
    for key in ['hits','shared','small','noncoprime','unreduced']:
        assert counts[key]>0
    print('Translated-grid transfer checks',dict(counts))
