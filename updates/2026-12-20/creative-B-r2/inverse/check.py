#!/usr/bin/env python3
"""Exact finite checks for FROBENIUS.md. No external Python packages."""
from fractions import Fraction
from itertools import combinations_with_replacement, product


# Dense polynomials over F_3, constant coefficient first.
def poly(coeff):
    out = [v % 3 for v in coeff]
    while out and not out[-1]:
        out.pop()
    return tuple(out)


def add(a, b, s=1):
    c = list(a) + [0] * max(0, len(b) - len(a))
    for i, x in enumerate(b):
        c[i] += s*x
    return poly(c)


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return poly(c)


def divrem(a, b):
    q = [0]*(len(a)-len(b)+1)
    while a and len(a) >= len(b):
        factor = a[-1]*b[-1] % 3
        i = len(a)-len(b)
        q[i] = factor
        a = add(a, (0,)*i+b, -factor)
    return poly(q), a


def quotient(a, b):
    q, r = divrem(a, b)
    assert not r
    return q


def gcd(a, b):
    while b:
        a, b = b, divrem(a, b)[1]
    return mul(a, (a[-1],))


def cube(a):
    return poly(x for c in a for x in (c, 0, 0))


def monics(top):
    return [v+(1,) for d in range(top+1) for v in product(range(3), repeat=d)]


def test_characteristic_three(top=4):
    # Independent of the two degree inequalities. For f=P/D in lowest
    # terms, f-f^3 has reduced denominator D^3. Test its numerator directly.
    squares = [mul(x, x) for x in monics(top)]
    pairs = tried = tests = 0
    for a, b in combinations_with_replacement(squares, 2):
        pairs += 1
        p, q = add(a, b), mul(a, b)
        h = gcd(p, q)
        p, q = quotient(p, h), quotient(q, h)
        if len(p) >= len(q):
            # f-f^3 is either zero at infinity or has a pole there.
            assert len(p) == len(q)
            continue
        d = q[::3]
        if cube(d) != q:
            continue
        assert d[-1] == 1
        tried += 1
        for seq in product(range(3), repeat=len(d)-1):
            # f(infinity) can be normalized to 0 in F_3.
            u = poly(seq)
            tests += 1
            assert add(mul(u, mul(d, d)), cube(u), -1) != p
    print(f"F3 monic denominator degrees 0..{top}  pairs={pairs}"
          f"  proper with cube denominators={tried}  numerator tests={tests}")


def test_degrees():
    ntests = 0
    for a, b in product(range(1, 401), repeat=2):
        m, n = sorted((a, b))
        while m < n:
            m *= 3
        m, n = sorted((m,n))
        assert m <= n < 3*m
        assert 3*(2*m) > 2*(m+n) or 3*(2*n) > 6*m+2*n
        ntests += 1
    print(f"Degree normalization and contradictory inequalities  pairs={ntests}")


def test_greedy():
    # These are finite prefixes for the transcendence statement. Every
    # successive n' with n'^2 >= n^3 gives a greedy tail if it persists.
    def independent_bases():
        for i in range(7):
            x = 2**(3**i)
            y = 3**(3**i)
            yield x**5 + y**2
            yield x**4*y**3+x
    roots = list(independent_bases())
    assert all(b*b >= a**3 for a, b in zip(roots, roots[1:]))
    print(f"independent bases  exact growth check={len(roots)} roots"
          f"  first four={roots[:4]}  last root bit length={roots[-1].bit_length()}")
    for title, seed, c, G, N, U in [
        ("power", 6, 1, lambda t: t**3, lambda t: t**3+t+1,
         lambda t: t**5+3*t-1),
        ("Chebyshev", 6, 1, lambda t: t**3-3*t,
         lambda t: t**3+t+1, lambda t: t**5+3*t-1),
        ("weighted", 6, 2, lambda t: t**3, lambda t: t**3+t,
         lambda t: t**5+3*t),
        ("positive-valuation", 6, 3, lambda t: t**3, lambda t: t**3+t,
         lambda t: t**5+3*t),
    ]:
        ns = []
        t = seed
        for i in range(7):
            for V in (N, U):
                n = Fraction(V(t), c**i)
                assert n.denominator == 1 and n.numerator >= 5
                ns.append(n.numerator)
            t = G(t)
        assert all(b*b >= a**3 for a, b in zip(ns, ns[1:]))
        tail = Fraction()
        for n in reversed(ns):
            tail += Fraction(1,n*n)
            assert tail*(n-1)**2 < 1
        print(f"{title}  exact greedy prefix={len(ns)} roots"
              f"  first four={ns[:4]}  last root bit length={ns[-1].bit_length()}")


if __name__ == "__main__":
    test_characteristic_three()
    test_degrees()
    test_greedy()
