"""Exact rank certificates for identities on products of conics and elliptic curves.

Work modulo a single good prime. The tested identity is cleared of all
denominators. The denominator of F itself belongs to the numerator basis,
so adding a constant always gives one free direction. Full augmented rank
equal to the number of basis elements rules out a solution over Q, even
if some of its coefficients could have bad reduction (see STATUS.md).
"""

from collections import Counter
from itertools import product
from random import Random

from flint import nmod_mat

P = 65537


def inv(v):
    assert v % P
    return pow(v, -1, P)


def certify(name, points, maps, basis, dens, outputs):
    stats = Counter()
    for key, step in maps:
        data = []
        for x in points:
            y = step(x)
            if y is None:
                continue
            r, s = basis(x), basis(y)
            e, f = dens(x), dens(y)
            data.append((r, s, e, f, outputs(x)))
        assert len(data) >= 2*len(r)
        for d, out in product(range(len(e)), range(len(outputs(points[0])))):
            rows = []
            for r, s, e, f, costs in data:
                u, v = e[d] % P, f[d] % P
                roots = costs[out]
                if not (u and v and all(k % P for k in roots)):
                    continue
                rhs = sum(inv(k*k) for k in roots)
                rows.append([(i*v-j*u) % P for i, j in zip(r, s)]+[u*v*rhs % P])
                if len(rows) == len(r)+7:
                    break
            assert len(rows) > len(r)
            rank = nmod_mat(rows, P).rank()
            assert rank <= len(r), (name, key, d, out, rank)
            if rank != len(r):
                print("Unresolved by rank:", name, key, d, out, rank)
            stats[rank == len(r)] += 1
    print(name, "basis", len(r), "ruled out", stats[True], "unresolved", stats[False])
    return stats


def conic(d, t):
    z = inv(1-d*t*t)
    return ((1+d*t*t)*z % P, 2*t*z % P)


def mul(d, a, b):
    x, y = a
    u, v = b
    return ((x*u+d*y*v) % P, (x*v+y*u) % P)


def power(d, p, k, unit):
    if k < 0:
        p = (p[0], -p[1])
    for _ in range(abs(k)):
        unit = mul(d, unit, p)
    return unit


def coupled():
    # Basis of the product of norm-one conics, reduced by x²=1+d y²,
    # u²=1+e v². Include every monomial up to bidegree (2,2).
    def basis(p):
        x, y, u, v = p
        return [i*j % P for i in (1, x, y, x*y, y*y) for j in (1, u, v, u*v, v*v)]

    def dens(p):
        x, y, u, v = p
        return (x*x, (x*u)**2, y*y*v*v, (x*u-y*v)**2, (x*v-y*u)**2,
                x*x*v*v, (x*u+1)**2, (x-u)**2)

    def outputs(p):
        x, y, u, v = p
        return [(n,) for n in (x*u, y*v, x*v+y*u, x*u+y*v, x+u, x*v-y*u)] + [
            (x*u, x*x*u), (x*v+y*u, x*x*v+u*u*y), (x, x*u), (x*u-1, (x*u)**2+1)]

    rng = Random(28202)
    units = {2: (3, 2), 3: (2, 1), 5: (9, 4), 7: (8, 3)}
    total = Counter()
    for d, e in ((2, 3), (2, 5), (3, 7)):
        points = []
        while len(points) < 75:
            i, j = rng.randrange(P), rng.randrange(P)
            if (1-d*i*i) % P and (1-e*j*j) % P:
                points.append(conic(d, i)+conic(e, j))

        def update(p, key):
            k, l, shift = key
            g = power(d, p[:2], k, units[d] if shift else (1, 0))
            h = power(e, p[2:], l, units[e] if shift else (1, 0))
            assert (g[0]**2-d*g[1]**2) % P == (h[0]**2-e*h[1]**2) % P == 1
            return g+h

        keys = product((2, 3), (2, -2, 3), (0, 1))
        maps = [(key, lambda p, k=key: update(p, k)) for key in keys]
        total += certify(f"Norm classes {d},{e}", points, maps, basis, dens, outputs)
    return total


def elliptic():
    # Finite-field test points suffice for a *cleared identity*, which
    # must hold in the coordinate ring. Use rational translation points.
    def basis(p):
        x, y = p
        return [pow(x, k, P) for k in range(7)]+[y*pow(x, k, P) % P for k in range(5)]

    def dens(p):
        x, y = p
        return (x, y, x*x, y*y, x*x*y*y, (x*x-1)**2, (x+y)**2, (x*x+y)**2)

    def outputs(p):
        x, y = p
        return [(n,) for n in (x, y, x+y, x*x+y, x*y, x*x-1)] + [
            (x, y), (x, x*x+1), (y, x*y), (x+y, x*x+y)]

    total = Counter()
    for a, u, v in ((-2, 0, 1), (0, 3, 5), (-1, 1, 2), (1, 2, 4), (-5, 2, 3)):
        b = v*v-u**3-a*u
        assert (4*a**3+27*b**2) % P
        squares = {y*y % P: y for y in range(1, P//2+1)}
        points = []
        for x in range(P):
            y = squares.get((x**3+a*x+b) % P)
            if y:
                points += [(x, y), (x, -y % P)]
            if len(points) == 64:
                break

        def add(p, q):
            if p is None:
                return q
            if q is None:
                return p
            x, y = p
            r, s = q
            if x == r:
                if (y+s) % P == 0:
                    return None
                slope = (3*x*x+a)*inv(2*y) % P
            else:
                slope = (s-y)*inv(r-x) % P
            g = (slope**2-x-r) % P
            h = (slope*(x-g)-y) % P
            assert (h*h-g**3-a*g-b) % P == 0
            return g, h

        def update(p, key):
            k, shift = key
            g = add(p, p)
            if g is None:
                return None
            if k == 3:
                g = add(g, p)
            if shift and g is not None:
                T = (u, shift*v % P)
                # Avoid the exceptional fibers of the generic addition formula.
                if g[0] == u:
                    return None
                g = add(g, T)
            return g

        maps = [(key, lambda p, k=key: update(p, k)) for key in product((2, 3), (0, -1, 1))]
        total += certify(f"Elliptic A={a},B={b},T={(u,v)}", points, maps, basis, dens, outputs)
    return total


if __name__ == "__main__":
    assert __debug__
    stats = coupled()+elliptic()
    print("Augmented rank exclusions", stats[True], "unresolved", stats[False])
    assert not stats[False]
