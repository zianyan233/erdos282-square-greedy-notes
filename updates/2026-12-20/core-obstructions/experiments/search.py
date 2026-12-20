"""Rational-function, coupled and arithmetic searches for exact greedy tails.

Each inconsistent interpolation system is a rigorous obstruction in its stated
numerator space. A consistent system still needs a polynomial identity. All
loops, degree ranges and integer sizes are bounded.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt, lcm
from random import Random

from flint import fmpz_mat
import sympy as sp

x, y = sp.symbols("x y")
rng = Random(282)
POINTS = [(Q(rng.randint(3, 43)), Q(rng.randint(2, 47))) for _ in range(45)]


def transformations():
    # Root N, next state, number of variables. Include rational transitions
    # with nonconstant denominator and a pole of order 2 or 3 at infinity.
    for i, j, b in product(range(-2, 3), [-1, 1], [-1, 0, 1]):
        g = x**2 + i*x + b + j/(x+b)
        yield (x,), (g, y), 1
        yield (x, x**2 + i*x + j), (x**3 + i*x + b + j/(x+b), y), 1
    for i, j in product(range(-2, 3), [-1, 1]):
        for g in (x*y+i*x+j, (y**4+i*y+j)/x, (y**3+i*y+j)/x,
                  (x*y**2+i*y+j)/(y+j), y*(x+i)+j*x, (x*y+j)**2/(x+i)):
            yield (x,), (y, g), 2
        for d in (y/2, y*2, y*(x+i)/(x+j), (y*x+i)/(x+j), y+i):
            yield (x*y,), (2*x**2+j, d), 2
        # Two outputs are x and y. Search for a rational function before
        # the block, with coupled renormalization after the second output.
        for g in (x*y+i*x+j, (y**3+j)/(x+i)):
            yield (x, y), (g, y*g+i*y+j), 2


def denominators(nvar):
    if nvar == 1:
        return [x**k + b*x + c for k in (2, 3, 4) for b in range(-2, 3)
                for c in (-2, -1, 0, 1, 2)]
    return [x*x, x*x*y*y, (x*y-1)**2, (x*y+1)**2] + [
        p for i in (-2, -1, 1, 2) for p in
        (x*x+i*y, x*x+i, y*y*(x*x+i), (y+i)*(x*x-1), x*x*(y+i),
         x*x*y*y+i, (x+y+i)**2, x*x+y*y+i*x*y, x*x*(y*y+i*x))]


def equations(cases, p, powers):
    fn = sp.lambdify((x, y), p, "math")
    rows = []
    for a, b, g, h, cost in cases:
        v, w = fn(a, b), fn(g, h)
        if not (v and w):
            continue
        row = [a**i*b**j*w-g**i*h**j*v for i, j in powers] + [cost*v*w]
        den = lcm(*(r.denominator for r in row))
        rows.append([int(den*r) for r in row])
        if len(rows) == len(powers)+6:
            break
    assert len(rows) >= len(powers)+4
    # These equations are necessary over Q, regardless of the orbit.
    assert max(abs(z).bit_length() for row in rows for z in row) <= 512
    mat, d, rank = fmpz_mat(rows).rref()
    ans = [Q(0)]*len(powers)
    for i in range(rank):
        pivot = next(j for j in range(len(powers)+1) if mat[i, j] != 0)
        if pivot == len(powers):
            return None
        ans[pivot] = Q(int(mat[i, len(powers)]), int(d))
    return sum(c*x**i*y**j for c, (i, j) in zip(ans, powers))


def identities():
    stats = Counter()
    found = set()
    # Quotient by duplicate maps before interpolation.
    for roots, (g, h), nvar in dict.fromkeys(transformations()):
        fn = sp.lambdify((x, y), (g, h, *roots), "math")
        cases = []
        for a, b in POINTS:
            u, v, *out = fn(a, b)
            # lambdify can produce a float for the literal 1/2.
            u, v = map(Q, (u, v))
            assert (u, v) == (Q(g.subs({x:a, y:b})), Q(h.subs({x:a, y:b})))
            if all(out):
                cases.append((a, b, u, v, sum(1/t**2 for t in out)))
        for p in denominators(nvar):
            k = sp.Poly(p, x, y).total_degree()
            powers = [(i, j) for i in range(k+1) for j in range(k+1-i if nvar == 2 else 1)]
            r = equations(cases, p, powers)
            stats[nvar, "tested"] += 1
            if r is None:
                stats[nvar, "inconsistent"] += 1
                continue
            f = sp.cancel(r/p)
            if sp.cancel(f-f.subs({x:g, y:h}, simultaneous=True)-sum(1/n**2 for n in roots)) != 0:
                stats[nvar, "failed polynomial identity"] += 1
                continue
            stats[nvar, "identity"] += 1
            found.add((str(roots), str(g), str(h), str(f)))
    print("Rational rank tests and symbolic checks", sorted(stats.items()))
    print("Distinct exact identities (roots, G1, G2, F)", sorted(found))


def gap_chains():
    # The two state variables are the root n and the integral gap d.
    # Exactly r = 1/(n^2-d), 0<d<2n-1. There is NO truncation of r'.
    lengths, best = Counter(), (0, 0, 0, [])
    for n0 in range(3, 1001):
        for d0 in range(1, 2*n0-1):
            if n0**4 % d0:
                continue
            n, d = n0, d0
            gaps = []
            for _ in range(16):
                if n.bit_length() > 2000:
                    break
                v, rem = divmod(n*n*(n*n-d), d)
                if rem:
                    break
                m = isqrt(v)+1
                gaps.append(d)
                if (m-1)**2 == v:
                    break
                assert m > n and 0 < m*m-v < 2*m-1
                n, d = m, m*m-v
            lengths[len(gaps)] += 1
            if len(gaps) > best[0]:
                best = (len(gaps), n0, d0, gaps)
    print("Integral reciprocal transitions (includes hits)", sorted(lengths.items()))
    print("First longest (length,n,d,gap bit lengths)", best[:3], [i.bit_length() for i in best[3]])


def pell():
    # w_j = sinh(j theta)/sinh(theta), c_j = cosh(j theta).
    # Require a step from 1/((t^2-1)u^2) to 1/((t^2-1)v^2)
    # via c_j * u/w_j. Allow the exponent to change at every step.
    best = (0, None)
    trials = moves = 0
    for t in range(2, 31):
        w, c = [0, 1], [1, t]
        for _ in range(2, 130):
            w.append(2*t*w[-1]-w[-2])
            c.append(2*t*c[-1]-c[-2])
        assert c[-1].bit_length() < 800
        table = {w[i]: c[i] for i in range(1, len(w))}
        for seed in range(1, 513):
            u, path, prev = seed, [], 1
            trials += 1
            for _ in range(12):
                if u.bit_length() > 2000:
                    break
                den = (t*t-1)*u*u
                n = isqrt(den)+1
                assert n > prev
                # Fraction n/u in lowest terms must equal c_j/w_j.
                r = Q(n, u)
                if table.get(r.denominator) != r.numerator:
                    break
                v = u*r.numerator
                assert Q(1, den) - Q(1, n*n) == Q(1, (t*t-1)*v*v)
                path.append(w.index(r.denominator))
                moves += 1
                prev, u = n, v
            if len(path) > best[0]:
                best = (len(path), (t, seed, path))
    print("Pell trials, transitions, longest (t,seed,indices)", trials, moves, best)


if __name__ == "__main__":
    assert __debug__
    identities()
    gap_chains()
    pell()
