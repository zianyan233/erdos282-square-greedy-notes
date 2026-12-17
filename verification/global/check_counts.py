"""Finite arithmetic checks for global/findings.md. Uses Python 3.10+, standard library only."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import gcd, isqrt, prod

def greedy(p, q, limit=8):
    roots = []
    for _ in range(limit):
        n = max((roots[-1] if roots else 0) + 1, 1 + isqrt((q - 1) // p))
        if n >= 5 and (not roots or n > roots[-1] + 1):
            assert p * (n - 1)**2 < q
            assert (2*n - 1)*(n + 1)**2 < n*n*(n - 1)**2
            assert (2*n - 1)*n < 4*(n - 1)**2
        roots.append(n)
        p, q = p*n*n - q, q*n*n
        if not p:
            return roots[::-1]
        g = gcd(p,q)
        p //= g
        q //= g
    return None

@lru_cache(maxsize=None)
def factor(n):
    a = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            a[p] = a.get(p,0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        a[n] = 1
    return a

def check(roots, q):
    fs = [factor(x) for x in roots]
    Dlist = [1] * len(roots)
    U = W = R = H = 1
    nonapex = prod(roots[1:])
    for p in set().union(*fs):
        vals = [f.get(p,0) for f in fs]
        e = max(vals)
        winners = [i for i,v in enumerate(vals) if v == e]
        f = 0
        qq = q
        while qq % p == 0:
            f += 1
            qq //= p
        assert f <= 2*e
        if f % 2:
            assert len(winners) >= 2 + int(p % 4 == 3)
            H *= p**(((f+1)//2) * (1+int(p % 4 == 3)))
        if f == 2*e:
            U *= p**e
        else:
            assert len(winners) >= 2
            if e >= 2:
                W *= p**e
            elif len(winners) == 2 and 0 in winners:
                assert p % 4 == 1 or p == 2
                Dlist[winners[1]] *= p
            else:
                R *= p
    assert q % (U*U) == 0 and nonapex % H == 0
    D = prod(Dlist)
    assert nonapex % (D*R*R*W) == 0
    u = [roots[0]//D] + [n//d for n,d in zip(roots[1:],Dlist[1:])]
    assert all((U*W*R) % x == 0 for x in u)
    for i,d in enumerate(Dlist):
        assert ((u[0]*(D//d))**2 + u[i]**2) % (d*d//gcd(q,d)) == 0
    if D == 1:
        return 'empty'
    if max(Dlist)**2 >= D:
        return 'single'
    bins = [[i] for i in range(1,len(Dlist))]
    def size(group):
        return prod(Dlist[i] for i in group)
    while len(bins) > 3:
        bins.sort(key=size)
        bins[:2] = [bins[0]+bins[1]]
    assert all(size(g)**2 <= D for g in bins)
    def modulus(group):
        return size(group)**2 // gcd(q,size(group))
    I = max(bins,key=modulus)
    A, M = size(I), modulus(I)
    C = gcd(D,q)
    Z = D//A
    assert min(Z,M)**6 * C >= D**3
    for i in I:
        d = Dlist[i]
        m = d*d//gcd(q,d)
        coeff = (u[0]*(A//d))**2
        assert gcd(coeff*u[i],m) == 1
        assert (coeff*Z*Z + u[i]**2) % m == 0
    return 'CRT'

def planted_examples():
    # Enforce an arbitrary choice of p or p^2 in each local modulus.
    primes = (5,13,37)
    D = prod(primes)
    for exps in product((1,2),repeat=3):
        t, l = 0, 1
        for p,h in zip(primes,exps):
            m = p**h
            r = next(j for j in range(m) if ((j*(D//p))**2 + 1) % m == 0
                     and (h == 2 or ((j*(D//p))**2 + 1) % (p*p)))
            t += l * (((r-t)*pow(l,-1,m)) % m)
            l *= m
        # For h=1 enforce exact valuation after the final CRT lift.
        while any(h == 1 and ((t*(D//p))**2+1) % (p*p) == 0
                  for p,h in zip(primes,exps)):
            t += l
        roots = [t*D, *primes[::-1]]
        x = sum(Fraction(1,n*n) for n in roots)
        assert greedy(x.numerator,x.denominator) == roots
        assert all((x.denominator % p == 0) == (h == 1) for p,h in zip(primes,exps))
        assert check(roots,x.denominator) == 'CRT'
        yield roots[0]

def gaps():
    count = 0
    for n in range(5,20001):
        for b in range(1,isqrt(2*n-2)+1):
            if n*n % b:
                continue
            v = (n*n//b)**2-n*n
            N = isqrt(v-1)+1
            assert N == n*n//b-b//2
            d = N*N-v
            assert d == (b*b//4 if b%2 == 0 else N+(b*b-1)//4)
            if b > 1 and b%2 and N**4 % d == 0:
                assert N <= ((b*b-1)//4)**4
            count += 1
    return count

if __name__ == '__main__':
    qmax = 1000
    counts, lengths = Counter(), Counter()
    visited = 0
    for q in range(2,qmax+1):
        for p in range(1,5*q//8+1):
            if gcd(p,q) != 1:
                continue
            visited += 1
            roots = greedy(p,q)
            if roots:
                counts[check(roots,q)] += 1
                lengths[len(roots)] += 1
    print(f'0 < p/q <= 5/8, q <= {qmax}, coprime inputs tested = {visited}')
    print('endpoints found within 8 steps by length =',dict(sorted(lengths.items())))
    print('of these by encoding branch =',dict(counts))
    print('extra 8 constructed CRT examples, last roots =',list(planted_examples()))
    print('integral square-gap transitions checked =',gaps())
    print('finite checks passed')
