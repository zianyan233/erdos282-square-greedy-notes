"""Exact two-step rational searches. No division or truncation of a remainder
is used except reduction by the gcd. A finite orbit segment is not a witness.
"""

from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from flint import fmpz

CLASSES = (1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 21, 30, 35)
LIMIT = 4096


def squareclass(a, b):
    # For a reduced ratio the class is that of ab, even when a > 1.
    v = a*b
    for d in CLASSES:
        if v % d == 0 and isqrt(v//d)**2 == v//d:
            return d
    return None


def take(a, b):
    assert 0 < a < b
    n = 1 + isqrt((b-1)//a)
    k, h = a*n*n-b, b*n*n
    assert a*(n-1)**2 < b <= a*n*n
    assert k*(n-1)**2 < b*(2*n-1)
    g = gcd(k, h)
    return n, k//g, h//g


def scan():
    # Start with every reduced a/b in this box in a listed square class.
    # Also take near-square reciprocals, including classes outside the list.
    seeds = {(a, b) for a in range(1, 101) for b in range(3*a, 3001)
             if gcd(a, b) == 1 and squareclass(a, b)}
    for n in range(3, 251):
        for k in range(1, 2*n-1):
            seeds.add((1, n*n-k))
    lengths = Counter()
    stats = Counter()
    best = {}
    for a0, b0 in sorted(seeds):
        a, b = a0, b0
        digits = []
        classes = [squareclass(a, b)]
        nonnested = False
        for i in range(9):
            if b.bit_length() > LIMIT:
                stats["height cutoff"] += 1
                break
            n, c, d = take(a, b)
            if not c:
                stats["exact hits"] += 1
                break
            if digits and n <= digits[-1]:
                stats["repeated digit rejected"] += 1
                break
            assert (fmpz(a)*n*n-b)*d == fmpz(b)*n*n*c
            nonnested |= d % b != 0
            a, b = c, d
            digits.append(n)
            classes.append(squareclass(a, b))
            if i % 2 == 0:
                continue
            if classes[-1] is None:
                break
            stats["two-step links"] += 1
            if classes[-1] != classes[-3]:
                stats["class switches"] += 1
            if nonnested:
                stats["links along nonnested paths"] += 1
            kinds = ["all"]
            if nonnested:
                kinds.append("nonnested")
                if len(set(classes[::2])) > 1 and None not in classes[::2]:
                    kinds.append("nonnested with switched block class")
                    if all(classes):
                        kinds.append("every class listed")
            for kind in kinds:
                if kind not in best or len(digits) > best[kind][0]:
                    best[kind] = len(digits), (a0, b0), classes[:], [v.bit_length() for v in digits]
        lengths[len(digits)] += 1
    print("Forward seeds", len(seeds), "strict digits before cutoff/exit/hit", sorted(lengths.items()))
    print("Two-step scan", dict(stats))
    for k, v in best.items():
        print("Longest", k, "(length, seed, classes, root bit lengths)", v)


def backwards():
    # Rational inverse steps x <- 1/n^2 + x along a bounded tree.
    # Retain exactly the branches whose next two roots reproduce the
    # prescribed digits and whose paired boundary is in the height box.
    # Start from positive nonzero tails, so an exact last hit is excluded.
    counts = Counter()
    best = None
    for d in (2, 3, 5, 6, 7, 10, 15):
        for j in range(1, 49):
            for k in range(2, 17):
                y = Fraction(j*j, d*k**8)
                if y >= Fraction(1, 64):
                    continue
                for m in range(5, 70):
                    if not m > 2 or y*m*m*(m-1)**2 >= 2*m-1:
                        continue
                    v = y + Fraction(1, m*m)
                    for n in range(3, m):
                        if v*n*n*(n-1)**2 >= 2*n-1:
                            break
                        x = v + Fraction(1, n*n)
                        a, b = x.numerator, x.denominator
                        assert x < Fraction(1, 3)
                        assert take(a, b) == (n, v.numerator, v.denominator)
                        assert take(v.numerator, v.denominator) == (m, y.numerator, y.denominator)
                        counts["valid pairs"] += 1
                        if b > 10**7 or a > 100000:
                            continue
                        dx = squareclass(a, b)
                        if not dx or dx == d:
                            continue
                        counts["switches in box"] += 1
                        if v.denominator % b and y.denominator % v.denominator:
                            counts["neither denominator divides the next"] += 1
                        candidate = (a+b, str(x), n, m, str(y), dx, d)
                        if best is None or candidate < best:
                            best = candidate
    print("Backward", dict(counts), "smallest switch (height sum, x, n, m, y, Dx, Dy)", best)


if __name__ == "__main__":
    assert __debug__
    scan()
    backwards()
