"""Finite sanity checks for the disclosure argument. No asymptotic inference."""
from fractions import Fraction as F
from itertools import product
from math import gcd, lcm
from random import Random


def modulus():
    # A known root may share a prime with d. A split contact is a real exception.
    restored = bad_split = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 31):
        for i, j in product(range(1, p), repeat=2):
            d, m = p*i, p*j
            L = lcm(d, m)
            A = (L//d)**2 + (L//m)**2
            unit = gcd(A, p**2) == 1
            if p % 4 == 3:
                assert unit
                restored += 1
            elif not unit:
                bad_split += 1
    assert bad_split > 0
    print(f'Restored {restored} inert contacts. {bad_split} split contacts lose a digit.')


def check():
    cap = F(177147, 41336)
    a = cap*16/81
    b = cap*4/9 - 1
    assert 16*a/81 == 3*((7-6*a-2*b)/2)
    print('Limiting x from the fourth earlier group', cap)
    rng = Random(282)
    counts = dict(direct=0, whole=0, partial=0)
    for _ in range(5000):
        x = F(rng.randint(400000, 428553), 100000)
        a = 16*x/81
        b = 4*x/9 - 1
        w = F(rng.randrange(201), 1000)
        sizes = [a*F(2,3)**j for j in range(1, 13)]
        g = [sizes[0]]
        d = [F(0)]
        for z in sizes[1:]:
            u = F(rng.randint(0,100),100)
            v = F(rng.randint(0,100),100)
            g.append(z*u)
            d.append(z*(1-u)*v*v)
        e, y = sum(d), sum(g)
        U = 2-a-b+w
        L = (b+y+2*e+w-a-1)/2
        V = 3*U-2*L
        if y < U or 5*a-b-y-2*e+w < 2:
            counts['direct'] += 1
            continue
        assert 0 < U and L < U and L+sizes[3] < V and sizes[2] < V
        small = list(range(3, len(g)))
        if g[1]+g[2] < V:
            order = [1, 2] + small
        elif g[1] < V:
            order = [1] + small
        else:
            order = [2] + small + [1]
        X = E = 0
        for j in order:
            if L < X+E:
                break
            assert X+g[j] < V+2*E
            if X+g[j] >= U:
                r = U-X
                assert r > 0
                M = 2*(a-w-e+E)+3*X
                assert M > 2*(g[j]-r)+max(1+y-g[j]-2*r,0)
                counts['partial'] += 1
                break
            X += g[j]
            E += d[j]
        if X+E > L:
            assert a+b-w+X+max(1+y-2*(a-w-e+E)-3*X, 0) < 2
            counts['whole'] += 1
    assert sum(counts.values()) == 5000 and min(counts.values()) > 0
    print('Exact rational route checks', counts)


if __name__ == '__main__':
    assert __debug__
    modulus()
    check()
