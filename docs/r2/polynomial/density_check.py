"""Verify exact ceiling and approximation inequalities in prime_density.md."""

from math import isqrt


def ceil_sqrt(a, b):
    h = isqrt((a-1)//b)+1
    assert b*(h-1)**2 < a <= b*h**2
    return h


def inert_primes(limit):
    sieve = bytearray([1])*limit
    for d in range(2, isqrt(limit)+1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit-1-d*d)//d + 1)
    for ell in range(1003, limit, 4):
        if sieve[ell]:
            yield ell


primes = list(inert_primes(3_000_000))
for j in range(4):
    h_hits = m_hits = 0
    for ell in primes:
        p = (ell + 15)//16 + j
        d = 16*p - ell
        assert 0 < d <= 16*(j+1) and ceil_sqrt(ell,p) == 4
        n = ceil_sqrt(16*ell,d)
        z = d*n*n - 16*ell
        m = ceil_sqrt(16*n*n*ell,z)
        s = z*m*m - 16*n*n*ell
        if m % ell == 0:
            m_hits += 1
            continue
        assert s > 0
        h = ceil_sqrt(16*m*m*n*n*ell,s)
        if h % ell:
            continue
        h_hits += 1
        k = h//ell
        assert s*k*k*ell < 64*m*m*n*n
        denominator = k*k*ell*z - 16*n*n
        numerator = 16*k*k*n*n*ell*ell
        assert 0 <= denominator*m*m - numerator < 2*k*s
        assert 0 < s*k*k*ell <= 64*m*m*n*n
    print("offset", j, "tested", len(primes), "third root multiples", m_hits,
          "fourth root multiples after excluding third", h_hits)
