"""Exact finite checks for PairDeletion.md. Requires Python 3.10+ only."""

from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod


def constants():
    x = Fraction(37, 20)
    sigma = Fraction(1, 10000)
    tail = 3 * x * Fraction(2, 3)**9
    exponent = x + sigma + Fraction(1, 6) - (Fraction(1, 2) - tail) / 21
    assert exponent < 2 - sigma
    print(f"tail={tail}, exponent={exponent}, margin={2 - sigma - exponent}")


def matchings():
    vertices = tuple(range(8))
    pairs = set(combinations(vertices, 2))
    match = []
    for v in range(7):
        m = {(v, 7)}
        m.update(tuple(sorted(((v+j) % 7, (v-j) % 7))) for j in range(1, 4))
        assert sorted(i for edge in m for i in edge) == list(vertices)
        match.append(m)
    assert len(pairs) == sum(map(len, match))
    assert set.union(*match) == pairs
    for bins in product(range(3), repeat=8):
        covered = set()
        for j in range(3):
            for m in match:
                covered.update((u, v) for (u, v) in m if j not in (bins[u], bins[v]))
        assert covered == pairs
    print(f"verified {len(match)} perfect matchings and all {3**8} bin assignments")


def prime(start, residues):
    p = start + (1 - start) % 4
    while p % 5 not in residues or any(p % i == 0 for i in range(3, isqrt(p) + 1, 2)):
        p += 4
    return p


def local_residue(p, d, rhs, lift):
    """Pick v with p | (dv)^2 + rhs^2 and p^2 dividing iff lift."""
    t = 2
    while pow(t, (p-1)//2, p) == 1:
        t += 1
    r = pow(t, (p-1)//4, p) * rhs * pow(d, -1, p) % p
    f = (d*r)**2 + rhs**2
    assert f % p == 0
    k = -(f//p) * pow(2*d*d*r, -1, p) % p
    if not lift:
        k = (k+1) % p
    ans = r + p*k
    assert (((d*ans)**2 + rhs**2) % (p*p) == 0) == lift
    return ans


def examples():
    # n_s=5a, n_t=5b, n_u=c, n_0=abc*v.  Bin {u} omits both endpoints
    # of the 5-label. Every prime of a,b,c is 1 mod 4 and occurs twice.
    a = prime(10**6, {1, 2, 3, 4})
    b = prime(25 * 10**8, {(2*a) % 5, (-2*a) % 5})
    c1 = prime(4 * 10**7, {1, 2, 3, 4})
    c2 = prime(c1+1, {1, 2, 3, 4})
    c = c1*c2
    D = a*b*c
    assert len({a, b, c1, c2}) == 4 and max(a, b, c)**2 < D
    assert (a*a + b*b) % 5 == 0
    count = 0
    for lifts in product([False, True], repeat=4):
        # A direct CRT lift, also choosing v coprime to 5.
        v, mod = 1, 5
        for (p, factor, rhs), lift in zip(
                [(a, a, 5), (b, b, 5), (c1, c, 1), (c2, c, 1)], lifts):
            r = local_residue(p, D//factor, rhs, lift)
            v += (r-v)*pow(mod, -1, p*p) % (p*p) * mod
            mod *= p*p
        assert gcd(v, 5*D) == 1
        roots = [5*a, 5*b, c, D*v]
        assert roots == sorted(set(roots))
        r = Fraction()
        for n in reversed(roots):
            r += Fraction(1, n*n)
            assert r < Fraction(1, (n-1)**2)
        L = lcm(*roots)
        q = r.denominator
        assert L == 5*D*v
        assert sum((L//n)**2 for n in roots)*q == r.numerator*L**2
        for p, lift in zip((a, b, c1, c2), lifts):
            assert (q % p == 0) != lift
            assert q % (p*p) != 0
        # During the CRT step the retained bin only sees c, v and 1.
        # a,b are recovered from the product Z=ab. Finally 5 divides a²+b².
        Z = D//c
        M = c*c//gcd(q, c)
        assert gcd(v, M) == 1 and ((v*Z)**2+1) % M == 0
        assert Z == a*b and (a*a+b*b) % 5 == 0
        assert sum(n % 5 == 0 for n in roots) == 2
        count += 1
    print(f"a={a}, b={b}, c={c1}*{c2}")
    print(f"verified {count} strict greedy endpoints with a disjoint omitted pair")


if __name__ == "__main__":
    constants()
    matchings()
    examples()
