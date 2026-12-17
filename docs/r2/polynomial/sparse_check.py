"""Exact finite tests of sparse.md.  Uses only Python's standard library."""

from fractions import Fraction
from math import gcd, isqrt


def step(r):
    h = isqrt((r.denominator - 1) // r.numerator) + 1
    assert h >= 4 and Fraction(1, h*h) <= r < Fraction(1, (h-1)**2)
    return h, r - Fraction(1, h*h)


def check_first(r, expected):
    assert Fraction(1, 20) <= r <= Fraction(1, 12)
    for wanted in expected:
        actual, r = step(r)
        assert actual == wanted and r > 0
    return r


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def near_sixteenth():
    count = 0
    for ell in range(10_003, 20_000, 4):
        if not is_prime(ell):
            continue
        for p in range((ell + 15)//16, (ell + 15)//16 + 8):
            d = 16*p - ell
            r = check_first(Fraction(p, ell), [4])
            assert r == Fraction(d, 16*ell)
            n, s = step(r)
            m, _ = step(s)
            delta = d*n*n - 16*ell
            assert s == Fraction(delta, 16*ell*n*n)
            assert n < ell and m % ell
            count += 1
    print("Every-prime window test, inputs", count)


def prime_progression():
    count = multiple = 0
    for v in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        u = 16*v
        for a in range(2, 160):
            ell = a*u*u + u*u//16 - 1
            if not is_prime(ell):
                continue
            x = Fraction(1, 16) + Fraction(1, u*u) + Fraction(1, ell*u*u)
            assert x.denominator == ell and ell % 4 == 3
            r = check_first(x, [4, u])
            assert r == Fraction(1, ell*u*u)
            n, s = step(r)
            m, _ = step(s)
            delta = n*n - ell*u*u
            assert n < ell and s == Fraction(delta, ell*u*u*n*n)
            assert (n*n - delta - u*u*(u*u//16 - 1)) % v**4 == 0
            if m % ell == 0:
                multiple += 1
                k = m // ell
                D = k*k*delta - u**4
                assert 0 < u*u*delta <= D*ell < (u*u + 2*k)*delta
                assert k*k*delta <= 16*u**4
            count += 1
    print("Square-modulus test, inputs", count, "fourth roots divisible by ell", multiple)


def pell_family():
    for b in range(4, 13):
        u = 2**b
        T = 9*u//4
        q = T*T - 1
        x = Fraction(q + 81, 16*q)
        assert x.denominator == q and q % 4 == 3
        r = check_first(x, [4, u])
        t, s = T, 1
        for i in range(b + 1):
            assert t*t - q*s*s == 1
            assert r == Fraction(1, q*(s*(u >> i))**2)
            h, r = step(r)
            assert h == t*(u >> i) and gcd(h, q) == 1 and r > 0
            assert h >= T**(2**i)
            t, s = 2*t*t - 1, 2*s*t
        assert t % 2 == 1 and r == Fraction(1, q*(s//2)**2)
        assert step(r)[0] == (t + 1)//2
        print("Pell family b", b, "q", q, "last predicted root bits", h.bit_length())


if __name__ == "__main__":
    near_sixteenth()
    prime_progression()
    pell_family()
