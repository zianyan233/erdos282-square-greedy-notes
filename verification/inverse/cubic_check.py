"""Check the local cubic and LCM identities on rational finite data.

No asymptotic statement or external height theorem is inferred by this test.
"""
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm, prod


def audit(roots, input_value):
    q = input_value.denominator
    tails = [input_value]
    denominators = [q]
    lcms = [1]
    for n in roots:
        tails.append(tails[-1] - Fraction(1, n*n))
        assert tails[-1] >= 0
        denominators.append(denominators[-1]*n*n)
        lcms.append(lcm(lcms[-1], n))
    raw = [d*f for d, f in zip(denominators, tails)]
    assert all(a.denominator == 1 for a in raw)
    raw = [a.numerator for a in raw]
    triples = exceptions = lcm_tests = 0
    for i, (n, m) in enumerate(zip(roots, roots[1:])):
        if not tails[i+2]:
            continue
        triples += 1
        a, b, c = raw[i:i+3]
        x, y = n*n, n*m
        assert b*y*y == a*x**3 - b*x*x + c*x
        g = gcd(a, b, c)
        assert g == gcd(a, denominators[i])
        # The elliptic transformation holds with every square divisor of B.
        # Complete factorization of the large test cases is unnecessary.
        A, B, C = a//g, b//g, c//g
        w = isqrt(B)
        if w*w != B:
            w = 1
        delta = B//(w*w)
        U = A*delta*x
        V = A*delta**2*w*y
        assert V**2 == U**3 - B*delta*U**2 + A*C*delta**2*U
        xp, yp = 9*U - 3*B*delta, 27*V
        aa = 27*delta**2*(3*A*C - B*B)
        bb = 27*B*delta**3*(9*A*C - 2*B*B)
        assert yp**2 == xp**3 + aa*xp + bb
        assert -4*aa**3 - 27*bb**2 == 3**12*A**2*C**2*delta**6*(B**2 - 4*A*C)
        s = n*n - 1/tails[i]
        t = m*m - 1/tails[i+1]
        assert s == Fraction(b, a) and t == Fraction(c, b)
        assert max(a, b, c)//g == tails[i].numerator*max(1, s, s*t)
        assert (b*b == 4*a*c) == (4*t == s)
        if 4*t == s:
            exceptions += 1
            u = isqrt(s.numerator)
            assert s == u*u and u > 0 and u % 2 == 0
            assert 2*u*m == 2*n*n - u*u
        for k in range(2, i+1):
            for r in range(3):
                j = i+r
                h = lcms[j-k]*prod(roots[j-k:j])
                assert Fraction(raw[j], g) <= q*h*h*tails[j]
                lcm_tests += 1
    return triples, exceptions, lcm_tests


def report(name, data):
    totals = [0, 0, 0]
    count = 0
    for roots, value in data:
        count += 1
        totals = [s + z for s, z in zip(totals, audit(roots, value))]
    print(name, "inputs", count, "triples", totals[0],
          "exceptions", totals[1], "lcm tests", totals[2])


def finite_words():
    for roots in combinations(range(2, 18), 6):
        yield roots, sum(Fraction(1, n*n) for n in roots)


def greedy():
    for u in range(1, 17):
        for v in range(max(2, u), 20):
            # Initial state from the unit-fraction Pell family in prior-sq.lean.
            x = Fraction(1, u*u*(v*v-1))
            tail = x
            roots = []
            for _ in range(8):
                if not tail:
                    break
                n = 1 + isqrt((tail.denominator-1)//tail.numerator)
                if roots:
                    n = max(n, roots[-1]+1)
                roots.append(n)
                tail -= Fraction(1, n*n)
            yield roots, x


report("finite words", finite_words())
report("greedy prefixes", greedy())
