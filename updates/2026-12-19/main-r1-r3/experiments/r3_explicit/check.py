"""Finite checks for R3_EXPLICIT.md. Uses exact integers and rational functions."""
from math import isqrt

import sympy as sp


def transitions():
    count = [0, 0]
    extendible = [0, 0]
    for x in range(32, 5001):
        for y in range(1, isqrt(2*x - 2) + 1):
            if x*x % y:
                continue
            b = x*x - y*y
            assert (x-1)**2 < b < x*x
            u = x*x // y
            b1 = b*x*x // (y*y)
            assert b1*y*y == b*x*x
            X = isqrt(b1-1)+1
            d = y//2
            assert X == u-d
            defect = X*X - b1
            assert defect == d*d + (u if y % 2 else 0)
            count[y % 2] += 1
            Y = isqrt(defect)
            if Y*Y == defect and X*X % Y == 0:
                extendible[y % 2] += 1
                if y % 2:
                    assert X + d*(d+1) == Y*Y
                    assert (d*(d+1))**2 % Y == 0
                    if d:
                        assert x*x < y**9
                    elif x % 2:
                        Z2 = x**3 + (x//2)**2
                        Z = isqrt(Z2)
                        assert Z*Z != Z2 or ((x*x-1)//4)**2 % Z != 0
    print("Exact steps by parity", count, "with square successor and next unit", extendible)


def surfaces():
    w, v, s, t = sp.symbols("w v s t")
    for D in [1, 2]:
        T = sp.chebyshevt(D, w)
        P = 4*D*D*v**2 - 4*D*v*w + 1
        Q = 4*v*T**2 + (v-1)**2
        M = (2*D*v)**(2*D)
        W = D*v + 1/(4*D*v)
        assert sp.cancel(P.subs(w, W)) == 0
        assert sp.cancel(Q.subs(w, W) - v*(M+v)*(M+1/v)/M) == 0
        H = sp.Poly(sp.cancel(Q.subs(w, W)).as_numer_denom()[0], v)
        assert sp.gcd(H, H.diff()).degree() == 0
        for U, coeff in [(v, 1), (t, t**2)]:
            sub = {w: 1/s, v: v if U == v else 1/t}
            P0 = sp.cancel(P.subs(sub)*s*coeff)
            Q0 = sp.cancel(Q.subs(sub)*s**(2*D)*coeff)
            assert P0.subs({s: 0, U: 0}) == Q0.subs({s: 0, U: 0}) == 0
            linear = []
            for F in [s, P0, Q0]:
                linear.append(sp.Matrix([sp.diff(F, x).subs({s: 0, U: 0})
                                         for x in [s, U]]))
            for i in range(3):
                for j in range(i):
                    assert sp.Matrix.hstack(linear[i], linear[j]).det() != 0
        print("Surface D =", D, "simple finite intersection degree", H.degree(),
              "and distinct boundary tangents at both corners")


if __name__ == "__main__":
    transitions()
    surfaces()
