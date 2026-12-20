"""Exact checks for the two-block bound and the weighted ordering argument."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt
from random import Random


def slopes():
    total = 0
    cases = 0
    for m, primes in [(5, (5,)), (25, (5,)), (65, (5, 13))]:
        M = m*m
        X, Y = 4096, 8
        pairs = [(x, y) for y in range(Y, 2*Y+1) if gcd(y, m) == 1
                 for x in range(1, X+1) if not (x*x+y*y) % M and gcd(x, y) == 1]
        a, b = pairs[0]
        bins, greedy = set(), set()
        for x, y in pairs:
            sign = tuple((x*b-a*y) % p == 0 for p in primes)
            key = (sign, (2*Y)**2*x//(M*y))
            assert key[1] <= 4*X*Y//M and key not in bins
            bins.add(key)
            if (m*y)**3 >= (m*x)**2:
                continue
            word = (4, m*y, m*x)
            start = r = sum(F(1, n*n) for n in word)
            assert gcd(start.denominator, m) == 1 and F(1, 20) < r < F(1, 12)
            for n in word:
                assert n == 1+isqrt((r.denominator-1)//r.numerator)
                r -= F(1, n*n)
            assert r == 0
            greedy.add(start)
        cap = 2**len(primes)*(4*X*Y//M+1)
        assert 0 < len(greedy) <= len(pairs) <= cap
        print('M', m, 'primitive pairs', len(pairs), 'cap', cap, 'greedy triples', len(greedy))
        total += len(greedy)
        cases += len(pairs)
    return cases, total


def vertices(edges):
    return sorted(set().union(*edges))


def average(edges):
    """Exact expected saving by conditioning on the earlier neighbors."""
    total = F(0)
    for v in vertices(edges):
        link = [(set(e)-{v}, w) for e, w in edges.items() if v in e]
        neighbors = sorted(set().union(*(a for a, _ in link)))
        k = len(neighbors)
        for j in range(1, k):
            subtot = 0
            for earlier in combinations(neighbors, j):
                left = set(earlier)
                i = sum(w for a, w in link if a <= left)
                o = sum(w for a, w in link if a.isdisjoint(left))
                subtot += min(2*i, o)
            total += F(subtot, (k+1)*comb(k, j))
    return total


def pair(edges, stats):
    if not edges:
        return F(0)
    d = Counter()
    for e, w in edges.items():
        for u in e:
            d[u] += w
    for (u, v), w in edges.items():
        z = d[u]+d[v]-2*w
        if 7*z <= 33*w:
            stats['edge' if z <= w else 'slope'] += 1
            assert 20*max(w, min(2*w, z)) >= 7*(z+w)
            return max(w, min(2*w, z))+pair(
                {e:t for e,t in edges.items() if u not in e and v not in e}, stats)
    for a, b, num, den in [(2, 1, 7, 33), (4, 3, 21, 113)]:
        for v in d:
            s = 0
            gone = {v}
            for e, w in edges.items():
                if v not in e:
                    continue
                u, = set(e)-{v}
                if b*d[u] >= a*w:
                    continue
                assert den*w < num*d[v]
                gone.add(u)
                s += w
                if den*s >= num*d[v]:
                    rest = {p:z for p,z in edges.items() if gone.isdisjoint(p)}
                    save = min(2*s, d[v]-s)
                    assert 20*save >= 7*(sum(edges.values())-sum(rest.values()))
                    stats['star' if a == 2 else 'smallStar'] += 1
                    return save+pair(rest, stats)
    stats['permutation'] += 1
    save = average(edges)
    assert 20*save >= 7*sum(edges.values())
    return save


def triple(edges):
    """Use one largest-degree endpoint per triple, then a disjoint set of pairs."""
    d, co = Counter(), Counter()
    for e, w in edges.items():
        for v in e:
            d[v] += w
        for p in combinations(e, 2):
            co[p] += w
    bad = good = 0
    for e, w in edges.items():
        v = max(e, key=d.get)
        if any(3*co[p] >= d[v] for p in combinations(e, 2) if v in p):
            good += w
        else:
            bad += w
    seen, matching = set(), []
    for (u, v), w in co.items():
        if 3*w >= max(d[u], d[v]) and seen.isdisjoint((u, v)):
            matching.append((u, v))
            seen.update((u, v))
    weight = sum(co[p] for p in matching)
    assert 5*weight >= good
    kept = 0
    for bits in product((0, 1), repeat=len(matching)):
        active = {p for p, on in zip(matching, bits) if on}
        merged = set().union(*active)
        mass = sum(w for e, w in edges.items()
                   if len(merged.intersection(e)) == 2 and tuple(sorted(merged.intersection(e))) in active)
        kept = max(kept, mass)
    assert 4*kept >= weight
    save = average(edges)
    assert 60*save >= bad
    assert 820*max(save, F(7, 20)*kept) >= 7*(bad+good)
    return bad, good


if __name__ == '__main__':
    assert __debug__
    slopes()
    rng = Random(282031)
    stats = Counter()
    tests = 0
    for weights in product(range(4), repeat=6):
        e = {p:w for p,w in zip(combinations(range(4), 2), weights) if w}
        assert 20*pair(e, stats) >= 7*sum(e.values())
        tests += 1
    # A star, a vertex with one small heavy neighbor, and complete graphs.
    examples = [{(0, i):1 for i in range(1, 8)},
                {**{p:8 for p in combinations(range(6), 2)}, (0, 6):5, (0, 7):5}]
    examples += [{p:1 for p in combinations(range(n), 2)} for n in range(5, 9)]
    for _ in range(400):
        examples.append({e:rng.randint(1, 100) for e in combinations(range(8), 2)
                         if rng.random() < 0.7})
    for e in examples:
        assert 20*pair(e, stats) >= 7*sum(e.values())
        tests += 1
    assert len(stats) == 5
    print('Pair graphs', tests, 'recursive cases', dict(stats))
    b = g = 0
    for r in range(250):
        edges = {p:rng.randint(1, 50) for p in combinations(range(8), 3)
                 if rng.random() < (0.97 if r % 2 else 0.18)}
        bad, good = triple(edges)
        b += bad
        g += good
    assert b and g
    print('Triple systems', 250, 'weight with small codegrees', b, 'other weight', g)
    assert F(42*20-7, 20*(2+3*41)) == F(833, 2500)
    print('Equal savings at T = 1 and V = 41. Product cost 833/2500.')
