"""Exact arithmetic smoke tests. No part of the Lean proof uses this output."""

from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod

import flint
from flint import fmpz


def radical(n):
    factors = fmpz(n).factor()
    assert prod(p**e for p, e in factors) == n
    assert all(p.is_prime() for p, _ in factors)
    return prod(int(p) for p, _ in factors)


def strict(a, m, steps):
    """Unreduced states, including the strict step after an ordinary equality."""
    a, m = fmpz(a), fmpz(m)
    for _ in range(steps):
        n = (m*m//a).isqrt()+1
        b, v = a*n*n-m*m, m*n
        assert 0 < b and a*(n-1)**2 <= m*m
        k = (v*v//b).isqrt()
        g = k.gcd(n)
        x, y = n//g, k//g
        assert (x*y).gcd(x*x+y*y) == 1 and n**3 < 4*(k+1)**2
        hit = b*k*k == v*v
        assert hit == (a*n*n*k*k == m*m*(n*n+k*k))
        if hit:
            assert m % (x*y) == 0 and v % k == 0 and n.gcd(m)*g % n == 0
            assert m*m*(x*x+y*y) == a*(g*x*y)**2
        yield n, k, m % (x*y) == 0, hit
        a, m = b, v


def forward():
    primes = [p for p in range(31, 252, 4) if all(p % i for i in range(2, isqrt(p)+1))]
    for name, seeds, depth in [('dyadic', [(2, 2**44)], 19),
                               ('inert', [(p, p) for p in primes], 18)]:
        passed = hits = max_bits = 0
        for a, m in seeds:
            rows = list(strict(a, m, depth))
            passed += sum(gate for _, _, gate, _ in rows)
            hits += sum(hit for _, _, _, hit in rows)
            max_bits = max(max_bits, rows[-1][1].bit_length())
            assert all(rows[i][1]+1 == rows[i+1][0] for i in range(depth-1))
        print(f'{name} seeds={len(seeds)} transitions={depth*len(seeds)} '
              f'xy|M={passed} hits={hits} max_bits(k)={max_bits}')
    successes = 0
    for p in primes:
        rows = list(strict(p, p, 4))
        roots = [int(row[0]) for row in rows] + [int(rows[-1][1])]
        common = lcm(*roots)
        height = sum((common//v)**2 for v in roots)
        rad = radical(common*height)
        successes += height**7 <= rad**8
    print(f'First shifted five-root window, S^7 <= R^8 for {successes}/{len(primes)} inert seeds')


def local_pell():
    a, g = 1, 1
    for _ in range(36):
        a, g = 3*a+4*g, 2*a+3*g
        assert a*a+1 == 2*g*g and (a*g) % 2 == 1
        n, k, gate, hit = next(strict(2, a, 1))
        assert (n, k) == (g, g*a) and gate and hit
        assert Fraction(2, a*a)-Fraction(1, g*g) == Fraction(1, (g*a)**2)
        assert gcd(g, a) == 1
    print('Pell, 36 separate seeds passed both the gate and the exact equality')


def sparse():
    count = pairs = hits = 0
    for b in range(3, 8):
        for m in [1, 3, 5]:
            t = 2**b*m
            r = Fraction(1, 16)+Fraction(1, 2**(2*b))+Fraction(1, 2**(2*b)*(t*t-1))
            z = t
            roots = [4, 2**b]
            for j in range(b, 0, -1):
                roots.append(2**j*z)
                z = 2*z*z-1
            e = z**3-(z-1)//2
            roots.extend([z, z*z, e])
            for n in roots:
                assert (n-1)**2*r < 1 < n*n*r
                r -= Fraction(1, n*n)
            assert r == Fraction(4*z*z-3*z+1, 4*z**4*(z-1)*e**2)
            for _ in range(6):
                n = isqrt(r.denominator//r.numerator)+1
                r -= Fraction(1, n*n)
                k = isqrt(r.denominator//r.numerator)
                hits += k*k*r == 1
                pairs += k % n == 0 and (k//n)**2+1 == 2*n*n
                count += 1
    print(f'Sparse, 15 forced prefixes, {count} further strict steps, Pell pairs={pairs} hits={hits}')


def digits(f, p):
    b = sum(x**(2*p) for x in f)
    d = sum(2*x**p*((x-x**p)//p) for x in f)
    return b % p, (b//p+d) % p


def local_tests():
    count = first_only = deep = wronskians = 0
    for roots in combinations(range(2, 25), 3):
        common = lcm(*roots)
        f = [common//n for n in roots]
        total = sum(x*x for x in f)
        r = sum(Fraction(1, n*n) for n in roots)
        assert r*common**2 == total
        for p in [2, 3, 5, 7, 11, 13]:
            top = [x for x in f if x % p]
            lo, hi = digits(top, p)
            assert (lo, hi) == (total % p, (total//p) % p)
            first_only += lo == 0 and hi != 0
            deep += (lo, hi) == (0, 0)
            count += 1
            a = [x % p for x in f]
            b = [x//p for x in f]
            if total % (p*p) == 0 and 0 < sum(x*x for x in a) < p*p:
                for i in range(len(f)):
                    if a[i]:
                        assert any((a[i]*b[j]-a[j]*b[i]) % p for j in range(len(f)))
                        wronskians += 1
    assert digits([2, 1], 5) == (0, 1)
    assert digits([7, 1], 5) == (0, 0)
    assert min(first_only, deep, wronskians) > 0
    print(f'Jet checks={count} single={first_only} double_or_deeper={deep} '
          f'nonvanishing rows={wronskians}')


if __name__ == '__main__':
    assert __debug__
    print('python-flint', flint.__version__)
    forward()
    local_pell()
    sparse()
    local_tests()
