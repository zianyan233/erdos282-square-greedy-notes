"""Exact finite audit for the half-integral Pell obstruction and the paper extension."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import hashlib


def Q(n, u):
    return n*n - u*u


def audit(n, u, m, v, tag):
    assert u > 0 and n > u and (n-1)**2 < Q(n, u)
    assert v > 0 and m > v and (m-1)**2 < Q(m, v)
    assert F(1, Q(n, u)) - F(1, n*n) == F(1, Q(m, v))
    d, e = 2*n/u, 2*m/v
    c = 2*m - u*(d*d - 2)/2
    k = 2*v - c*e
    lam = (k*k - c*c)/u
    assert 4*v*v == u*u + c*u*(d*d - 2) + c*c
    assert 2*v*k == u*u - c*c
    if c:
        assert c*c*lam == u**3 - 2*c*c*u - (u+c*(d*d-2))*k*k
    if tag == 'H':
        assert c == 0 and 2*v == u and e == d*d-2
    elif tag == 'R':
        assert c == u and k == 0 and v == n and e == d
    else:
        assert u != c and c > 0 and k > 0
        t = d*k/(u-c)
        assert c*t*t == u+2*c-lam
        assert k*k == c*lam*t*t + (c-lam)**2
        assert c*(c+lam)*t == k*(k*t - lam*d)
        if tag == 'B':
            assert lam == 0 and k == c
            assert u == c*(t*t-2) and d == t*(t*t-3)
            assert 2*v == c*(t*t-1)*(t*t-3) and e == t**4-4*t*t+2
        elif tag == 'A':
            assert lam == c and k == c*t
            assert u == c*(t*t-1) and d == t*t-2
            assert 2*v == c*t*(t*t-2) and e == t*(t*t-3)
        else:
            raise AssertionError(tag)


def half_integral(bound=1536):
    counter = Counter()
    examples = {}
    for d in range(3, bound+1):
        for u in range(1, d):
            if (u*d) % 2:
                continue
            counter["valid"] += 1
            n = u*d//2
            assert (n-1)**2 < n*n - u*u
            # 16 times the next reciprocal remainder.
            w = u*u*d*d*(d*d-4)
            m = isqrt((w-1)//16)+1
            assert (m-1)**2*16 < w <= 16*m*m
            if w % 16:
                continue
            v = isqrt(m*m-w//16)
            if v == 0 or v*v != m*m-w//16 or (2*m) % v:
                continue
            e = 2*m//v
            assert (m-1)**2 < m*m-v*v
            if 2*v == u:
                tag = 'H'
                assert e == d*d-2
            elif u == 1:
                tag = 'R'
                assert d == 2*v and e == d
            else:
                tag = 'B'
                assert d % 2 == 0 and e == 2*v-1
            if tag != 'H' or d < 40:
                audit(n, F(u), m, F(v), tag)
            counter[tag] += 1
            examples.setdefault(tag, (n,u,d,m,v,e))
    print("Integral parameters d <=", bound, dict(counter))
    print("First (n,u,d,m,v,e) in each branch", examples)


def rational_examples():
    # A links can occur as soon as u is rational.
    audit(24, F(48,23), 275, F(5), 'A')
    print("A link checked with n=24, u=48/23, m=275, v=5")
    # Symbolic checks in the proof are cross-checked by rational arithmetic.
    # A formal B followed by A satisfies all transfer identities, although
    # an integer orbit cannot use the sequence at this scale.
    for t in range(3, 200):
        T = t*t-2
        u = F(T)
        v = F((t*t-1)*(t*t-3), 2)
        w = F(T*(T*T-2), 4)
        n = u*t*(t*t-3)/2
        m = v*(T*T-2)/2
        z = w*T*(T*T-3)/2
        audit(n, u, m, v, 'B')
        audit(m, v, z, w, 'A')
        assert any(j.denominator != 1 for j in (n, m, z))
    print("197 formal B to A transfers checked with rational roots, each failing at least one integrality test")


if __name__ == "__main__":
    print("HalfIntegral.lean sha256", hashlib.sha256(Path(__file__).with_name('HalfIntegral.lean').read_bytes()).hexdigest())
    half_integral()
    rational_examples()
