"""Exact cancellation of reflected reciprocal-square progressions.

A shift a/q contributes pi^2/q^2 times csc^2(pi*a/q), minus finitely
many rational terms if the starting index is moved. At a common period
L the infinite part has eventually periodic coefficients. Compare the
kernels of the coefficient and cyclotomic maps using exact arithmetic.
"""

from math import gcd

import sympy as sp

z = sp.Symbol("z")


def study(period):
    mod = sp.Poly(sp.cyclotomic_poly(period, z), z, domain=sp.QQ)
    values, tails = [], []
    for q in sp.divisors(period):
        if q == 1:
            continue
        for a in range(1, q//2 + 1):
            # Include imprimitive shifts, and count both halves when 2a=q.
            v = sp.Poly(z**(period*a//q), z, domain=sp.QQ)
            csc = (-4*v * ((v-1)**2).invert(mod)).rem(mod)
            values.append([csc.nth(i)/q**2 for i in range(mod.degree())])
            tails.append([int((j-a) % q == 0)+int((j+a) % q == 0)
                          for j in range(1, period+1)])
    V, T = sp.Matrix(values).T, sp.Matrix(tails).T
    ker, zero = V.nullspace(), T.nullspace()
    assert all(V*v == sp.zeros(V.rows, 1) for v in zero)
    signed = [T*v for v in ker if T*v != sp.zeros(period, 1)]
    assert all(min(t) < 0 < max(t) for t in signed)
    print(f"L={period:2} shifts={T.cols:3} cancel_pi={len(ker):3} "
          f"finite_tail={len(zero):3} periodic_quotient={len(ker)-len(zero):2}")
    return len(ker)-len(zero)


def departures():
    # Exact verification of the symbolic initial digits and the new
    # divisibility bound at a finite set of b. No unbounded orbit replay.
    from math import isqrt
    for b in range(3, 13):
        u = 2**b
        q = u*u-1
        a, d = 1, q
        n = u
        for i in range(b+1):
            r = isqrt((d-1)//a)+1
            expected = u if i == 0 else (u >> (i-1))*n
            assert r == expected and a*(r-1)**2 < d < a*r*r
            a, d = a*r*r-d, d*r*r
            g = gcd(a, d)
            a, d = a//g, d//g
            assert d.bit_length() < 400000
            if i > 0:
                n = 2*n*n-1
        assert d == n*n-1 and a == 1
        m = n**3-(n-1)//2
        for r in (n, n*n, m):
            assert r % 2 and a*(r-1)**2 < d < a*r*r
            a, d = a*r*r-d, d*r*r
            g = gcd(a, d)
            a, d = a//g, d//g
        assert d % 2**(4*b) == 0 and (a*(d >> (4*b))) % 8 == 7
        w = isqrt((d-1)//a)+1
        print(f"b={b:2} n_bits={n.bit_length():5} m_bits={m.bit_length():6} "
              f"first_following_v2={(w & -w).bit_length()-1} threshold={2*b-1}")


if __name__ == "__main__":
    assert __debug__
    for L in [6, 8, 10, 12, 15, 16, 20, 24, 30, 36, 48, 60, 84, 120]:
        study(L)
    departures()
