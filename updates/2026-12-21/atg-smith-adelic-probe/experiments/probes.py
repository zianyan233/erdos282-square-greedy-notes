"""Bounded exact replays, integral probes and prefix counts. Run with python3 -B."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, log, prod
from random import Random

import flint
from flint import fmpz, fmpz_mat


def factors(n):
    assert 0 < n and n.bit_length() <= 128
    result = {int(p): e for p, e in fmpz(n).factor()}
    assert prod(p**e for p, e in result.items()) == n
    assert all(fmpz(p).is_prime() for p in result)
    return result


def vp(n, p):
    assert n > 0
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def root(x):
    return 1 + isqrt((x.denominator - 1) // x.numerator)


def replay(word):
    start = rem = sum(F(1, n*n) for n in word)
    assert F(1, 20) <= start <= F(1, 12)
    for n in word:
        assert rem > 0 and n == root(rem)
        rem -= F(1, n*n)
        assert 0 <= rem*n**3 < 4
    assert rem == 0
    return start


def rank_mod(rows, p):
    rows = [[int(x) % p for x in row] for row in rows]
    k = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[k], rows[i] = rows[i], rows[k]
        inv = pow(rows[k][j], -1, p)
        for i in range(k + 1, len(rows)):
            z = rows[i][j]*inv
            rows[i] = [(x-z*y) % p for x, y in zip(rows[i], rows[k])]
        k += 1
    return k


def smith(rows, primes=None, complete=True, row_gains=None):
    """For positive integer scales use exact powers, including the Gram discount."""
    mat = fmpz_mat(rows)
    snf = mat.snf()
    assert snf.is_snf()
    ds = [abs(int(snf[i, i])) for i in range(min(mat.nrows(), mat.ncols())) if snf[i, i]]
    r = len(ds)
    assert r and r == mat.rank()
    D = prod(ds)
    energy = sum(x*x for row in rows for x in row)
    assert D**2*r**r <= energy**r
    if primes is None:
        primes = sorted(factors(D))
    prices = {t: F(1) for t in (1, 2, 3)}
    row_prices = {t: F(1) for t in prices}
    if row_gains is not None:
        assert r == len(row_gains) == len(rows)
        assert all(x % c == 0 for row, c in zip(rows, row_gains) for x in row)
    depths, defects = {}, {}
    for p in sorted(primes):
        vals = [vp(d, p) for d in ds]
        depths[p] = sum(vals)
        defects[p] = r - rank_mod(rows, p)
        assert depths[p] == vp(D, p)
        assert defects[p] == sum(v > 0 for v in vals)
        if row_gains is not None:
            forced = [vp(c, p) for c in row_gains]
            assert all(a <= b for a, b in zip(sorted(forced), sorted(vals)))
        for t in prices:
            prices[t] *= r / sum(F(1, p**(t*v)) for v in vals)
            if row_gains is not None:
                row_prices[t] *= r / sum(F(1, p**(t*v)) for v in forced)
    if complete:
        assert prod(p**v for p, v in depths.items()) == D
    for t, z in prices.items():
        assert row_prices[t] <= z and z**r <= D**t
    if row_gains is not None:
        z = row_prices[1]
        print(f'  matched row loss(t=1)={log(z.numerator)-log(z.denominator):.4f}')
    return D, depths, defects, energy, prices


@dataclass(frozen=True)
class Block:
    num: int
    q: int
    n: int
    A: int
    B: int
    G: int
    J: int

    @property
    def slope(self):
        return F(self.A, self.B)-1


def block(word, piece, known_primes):
    x = replay(word)
    q = x.denominator
    L = lcm(*piece)
    E = lcm(*(set(word)-set(piece)))
    R = lcm(q, E**2)
    G = lcm(L**2, R)//R
    A = sum((L//n)**2 for n in piece)
    B = (L//min(piece))**2
    assert A % G == 0
    assert 0 <= F(A, B)-1 < F(4, min(piece))
    assert prod(p**vp(L, p) for p in known_primes) == L
    for p in known_primes:
        assert vp(G, p) == max(0, 2*vp(L, p) - max(vp(q, p), 2*vp(E, p)))
    J = gcd(L**2, R)
    assert J*G == L**2 and B*min(piece)**2 == L**2
    assert A//G == J*(x-sum(F(1, n*n) for n in set(word)-set(piece)))
    return Block(x.numerator, q, min(piece), A, B, G, J)


def probe(label, blocks, primes, whole=False, complete=False):
    m = len(blocks)
    assert len({b.q for b in blocks}) == 1
    assert len({b.num for b in blocks}) == m
    assert len({b.slope for b in blocks}) == m
    rows = [[b.A * (b.A-b.B)**j * b.B**(m-1-j) for j in range(m)] for b in blocks]
    det = prod(b.A for b in blocks)
    bill = prod(b.G for b in blocks)
    mixed = 1
    outside = {p for p in primes if blocks[0].q % p}
    all_p = set(primes)
    for b, c in combinations(blocks, 2):
        delta = c.A*b.B - b.A*c.B
        pair = gcd(c.G*b.B, b.G*c.B)
        assert delta and delta % pair == 0
        u, v = b.J*c.n**2, c.J*b.n**2
        assert delta*gcd(u, v) == pair*((c.A//c.G)*u-(b.A//b.G)*v)
        assert abs(delta) == b.B*c.B*abs(b.slope-c.slope)
        assert abs(b.slope-c.slope) < max(F(4, b.n), F(4, c.n))
        assert pair % (gcd(c.G, b.G) * gcd(c.B, b.B)) == 0
        det *= delta
        bill *= pair
        mixed *= gcd(c.G, b.G)
        if complete:
            all_p.update(factors(abs(delta) >> vp(abs(delta), 2)))
    if complete:
        for b in blocks:
            all_p.update(factors(b.A))
    assert fmpz_mat(rows).det() == det and det % bill == 0
    if whole:
        assert len({b.n for b in blocks}) == 1
        assert det == bill * prod(b.num for b in blocks) * prod(
            c.num-b.num for b, c in combinations(blocks, 2))
    row_gains = [b.G*gcd(b.G, b.B)**(m-1) for b in blocks]
    assert bill % prod(row_gains) == 0
    D, depths, defects, energy, prices = smith(rows, all_p, complete, row_gains)
    assert abs(det) == D
    assert energy <= m*sum((b.A*b.B**(m-1))**2 for b in blocks)
    for p in all_p:
        g, u = [vp(b.G, p) for b in blocks], [vp(b.B, p) for b in blocks]
        charge = sum(g) + sum(min(g[i]+u[j], g[j]+u[i]) for i, j in combinations(range(m), 2))
        assert vp(bill, p) == charge <= depths[p]
        assert sum(x > 0 for x in g) <= defects[p]
        if whole and blocks[0].q*blocks[0].n % p:
            assert [vp(c, p) for c in row_gains] == [m*v for v in g]
            assert charge == m*sum(g)
    if whole:
        # These words have exactly two occurrences of each outside power.
        # S = {2}. Clearing the scale 1/m gives an integer comparison.
        q = blocks[0].q
        assert q == 1 << vp(q, 2) and blocks[0].n == 4
        mass_product = prod(b.G >> vp(b.G, 2) for b in blocks)
        assert mass_product**m == bill >> vp(bill, 2)
        height_product = D >> vp(D, 2)
        assert height_product % mass_product**m == 0
        print(f'  S={{2}} t=1/M  sum(W)/(M log q)={log(mass_product)/(m*log(q)):.5f} '
              f'H/(M^2 log q)={log(height_product)/(m*m*log(q)):.5f} excess=0')
    info = ' '.join(f'{p}={defects[p]}/{depths[p]}' for p in sorted(outside))
    print(f'{label} M={m} q=2^{blocks[0].q.bit_length()-1} rank-defect/depth {info}')
    print(f'  log(bill)={log(bill):.3f} log|det|={log(D):.3f} '
          f'Gram={m/2*(log(energy)-log(m)):.3f} log(pair gcd product)={log(mixed):.3f}')
    print(f'  {"all" if complete else "selected"} primes={len(all_p)} '
          f'loss(t=1)={log(prices[1].numerator)-log(prices[1].denominator):.4f}')
    return mixed


def dyadic_families():
    # The two roots u-d and u (in binary exponents) cancel exactly outside 2.
    # Dyadic factors may be arbitrarily large. No q is inferred from a float.
    suites = [
        (64, [(5, 25), (5, 35), (5, 45), (5, 55), (13, 39), (17, 34)]),
        (230, [(5, 85), (13, 117), (25, 125), (17, 170), (65, 195)]),
    ]
    for u, pairs in suites:
        ps = {2} | {p for d, _ in pairs for p in factors(d)}
        words = [(4, d << (u-k), d << u) for d, k in pairs]
        for (d, k), word in zip(pairs, words):
            assert (4**k+1) % (d*d) == 0
            assert replay(word).denominator == 4**u
        blocks = [block(w, w[1:], ps) for w in words]
        assert [b.G for b in blocks] == [d*d for d, _ in pairs]
        mix = probe('last pair', blocks, ps, complete=(u == 64))
        assert mix > 1
        whole = [block(w, w, ps) for w in words]
        for w, b in zip(words, whole):
            assert prod(n >> vp(n, 2) for n in w) == b.G >> vp(b.G, 2)
        probe('whole word', whole, ps, whole=True)
        # Duplicate projective coordinates do occur. Changing the earlier prefix
        # preserves the last pair and the denominator. A zero minor pays nothing.
        w = words[0]
        v = (4, 32, *w[1:])
        b, c = block(w, w[1:], ps), block(v, v[2:], ps)
        assert b.num != c.num and b.q == c.q and b.slope == c.slope
        assert b.G == c.G > 1 and b.A*c.B == b.B*c.A
        print('  equal-slope control verified')
    # Measure the slack in the slope separation bound on real inputs.
    count = tight = 0
    best = None
    for m in (5, 13):
        for u in range(8, 81):
            pairs = []
            for k in range(1, u-2):
                if (4**k+1) % (m*m):
                    continue
                w = (4, m << (u-k), m << u)
                if w[1]**3 >= w[2]**2:
                    continue
                b = block(w, w[1:], {2, m})
                assert b.q == 4**u
                pairs.append(b)
            for b, c in combinations(pairs, 2):
                price = gcd(b.G*c.B, c.G*b.B)
                d = abs(c.A*b.B-b.A*c.B)
                assert d % price == 0 and d
                best = min(best or d//price, d//price)
                tight += d == price
                count += 1
    print(f'dyadic same-prime slope pairs={count} equalities={tight} minimum integer slack={best}')


def grid(q):
    grouped = defaultdict(list)
    alphabet, support = set(), set()
    for a in range((q+19)//20, q//12+1):
        if gcd(a, q) != 1:
            continue
        x = F(a, q)
        rem, P = x, []
        while True:
            assert len(P) < 20 and rem >= F(1, q)
            n = root(rem)
            assert not P or P[-1]**3 < 4*n*n
            assert (n-1)**2 < q
            alphabet.add(n)
            support.update(factors(n))
            before, rem = rem, rem - F(1, n*n)
            if rem < F(1, q):
                assert 0 <= rem and before*prod(P) <= 4**len(P)*x
                grouped[tuple(P)].append((a, n))
                break
            P.append(n)
    M = sum(map(len, grouped.values()))
    best = None
    for y in sorted(alphabet):
        C = sum(n <= y for n in alphabet) + F(q, y*y)+1
        tot = F(0)
        for P, rows in grouped.items():
            assert len({X for _, X in rows}) == len(rows)
            B = F(q*4**len(P), 12*prod(P))
            assert len(rows) <= min(B, C)
            tot += min(B, C)
        best = min(best or (tot, y), (tot, y))
    assert M <= best[0]
    k = next(i for i in range(32) if q < 2**(2**i))
    assert max(map(len, grouped)) <= 2*k+4
    print(f'grid q={q} inputs={M} prefixes={len(grouped)} primes={len(support)} '
          f'minimum tested finite price={float(best[0]):.3f} Y={best[1]}')


def cylinders(N, H):
    """Partition [1/16,1/9) by the prefix before the first root >= N.
    Retain partial cells cut by an ancestor. Check the prime-power discrepancy.
    """
    def gap(n):
        return F(1, (n-1)**2)-F(1, n*n)

    stack = [(4, gap(4))]
    cells, clipped, tests = 0, 0, 0
    length = F(0)
    while stack:
        m, top = stack.pop()
        clipped += top < gap(m)
        for n in range(m+1, N):
            if F(1, n*n) < top:
                stack.append((n, min(gap(n), top-F(1, n*n))))
        h = min(top, F(1, (N-1)**2))
        length += h
        cells += 1
        first = isqrt(h.denominator//h.numerator)+1
        # h may be too small for any mass up to H.
        assert first >= N
        if first > H:
            continue
        widths = {n: min(h, F(1, (n-1)**2))-F(1, n*n) for n in range(first, H+1)}
        assert sum(widths.values()) == h-F(1, H*H)
        for d in range(2, 17):
            mass = sum(w for n, w in widths.items() if n % d == 0)
            assert mass <= h/d + 2*gap(first)
            tests += 1
    assert length == gap(4)
    print(f'prefix cylinders N={N} H={H} cells={cells} clipped={clipped} divisor tests={tests}')


def main():
    assert __debug__
    print('python-flint', flint.__version__, 'FLINT', flint.__FLINT_VERSION__)
    rng = Random(282)
    counts = Counter()
    for i in range(90):
        m, n, r = 2+i%4, 2+(i//4)%4, 1+i%2
        L = fmpz_mat([[rng.randint(-6, 6) for _ in range(r)] for _ in range(m)])
        R = fmpz_mat([[rng.randint(-6, 6) for _ in range(n)] for _ in range(r)])
        T = L*R
        if T.rank():
            smith([[int(x) for x in row] for row in T.tolist()])
            counts[T.rank()] += 1
    print('rectangular and square Smith tests by rank', dict(sorted(counts.items())))
    dyadic_families()
    cylinders(60, 128)
    for q in (997, 4096, 65536, 262144):
        grid(q)
    print('PASS. Exact integer and rational checks. Displayed logarithms are rounded.')


if __name__ == '__main__':
    main()
