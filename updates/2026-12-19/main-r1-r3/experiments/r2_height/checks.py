"""Exact finite checks for R2_HEIGHT.md. No asymptotic or height theorem is tested."""
from fractions import Fraction as F
from math import gcd, isqrt
import sympy as S


def step(r):
    a, b = r.as_integer_ratio()
    n = isqrt((b - 1) // a) + 1
    assert F(1, n**2) <= r and (n == 1 or r < F(1, (n-1)**2))
    return n, r - F(1, n**2)


def accounting():
    triples = 0
    for q in range(13, 200):
        for p in range((q+19)//20, q//12+1):
            if gcd(p, q) != 1:
                continue
            r = F(p, q)
            history = []
            for _ in range(6):
                if not r:
                    break
                a, b = r.as_integer_ratio()
                x, nxt = step(r)
                s = x*x - 1/r
                assert a*x*x <= 4*b
                if nxt:
                    g = gcd(b, x*x)
                    D = (a*x*x-b)//g
                    d = gcd(D, g)
                    assert nxt.denominator*g*d == b*x*x
                    assert nxt.numerator*g*d == a*s
                    loss = g*d
                else:
                    loss = 1
                history.append((a, x, s, loss))
                if len(history) >= 3:
                    (a0, x0, s0, l0), (a1, x1, s1, l1), (a2, _, _, _) = history[-3:]
                    assert a0*s0 == a1*l0 and a0*s0*s1 == a2*l0*l1
                    assert a0*x0**4-a1*l0*(x0*x0+x1*x1)+a2*l0*l1 == 0
                    triples += 1
                r = nxt
    print(f'Primitive triples and exact loss identities checked for {triples} triples.')


def jumps():
    for t in range(2, 502, 2):
        x = t*t + 1
        h = (t**3+3*t)//2
        L = h + x*x
        assert 4*(h*h+1) == x*x*(t*t+4)
        assert (L*L+1) % (x*x) == 0 and gcd(L, x) == 1
        r = F(1, x*x)+F(1,(x*L)**2)
        assert r.denominator == L*L and step(r) == (x, F(1,(x*L)**2))
        assert step(step(r)[1]) == (x*L, 0)
        y, z = x**3, x**6
        r = sum((F(1, v*v) for v in [x, y, z]), F(0))
        for v in [x, y, z]:
            root, r = step(r)
            assert root == v
        assert not r
    print('250 coprime last pairs and 250 triples with a cubic jump checked.')


def departures():
    x, Q, M = S.symbols('x Q M', positive=True)
    K = M/Q**2
    c = (K-1)/2
    y = x*x/Q+Q*c
    s1 = S.cancel(y**2-x**4/Q**2+x**2)
    assert S.cancel(4*Q**2*s1-4*Q*M*y-Q**4+M**2) == 0
    z2 = (x+1)*(2*x*x-2*x+1)
    A = 4*x*x-3*x+1
    assert S.cancel((z2/2)**2-x**4*(x*x-1)-(x+1)*A/4) == 0
    assert S.cancel(1/(x**4*(x*x-1))-4/z2**2-A/(x**4*(x-1)*z2**2)) == 0
    res = S.resultant(A, x*(x-1)*z2, x)
    assert res != 0
    print(f'Departure identities checked. The resultant at Q=1 is {res}.')


def model():
    for eps in (F(0), F(1, 1000), F(1, 10), F(1, 2)):
        a = 2/(6-eps)
        W = [F(1)]+[a*F(2, 3)**(k-1) for k in range(1,101)]
        H = [F(2)]+[(4-eps)*w for w in W[1:]]
        assert H[1]+2*W[1] == 2
        for k in range(2,101):
            assert H[k]+2*W[k]-H[k-1] == eps*W[k]/2
        assert 6*a-2 == eps*a
    print('Four formal profiles checked through offset -100.')


if __name__ == '__main__':
    accounting()
    jumps()
    departures()
    model()
