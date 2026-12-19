"""Exact finite checks for R3_CASCADE.md. No claim of formal verification."""
from fractions import Fraction as Q
from math import factorial, gcd, isqrt, lcm


def root(r):
    return isqrt((r.denominator - 1) // r.numerator) + 1


def supported_part(n, support):
    value = 1
    for p in support:
        while n % p == 0:
            n //= p
            value *= p
    return value


def orbit(r, limit):
    remainders, roots = [r], []
    for _ in range(limit):
        if not r:
            break
        n = root(r)
        assert n >= 4
        r -= Q(1, n*n)
        assert 0 <= r < Q(4, n**3)
        roots.append(n)
        remainders.append(r)
    return remainders, roots


def check_slots(remainders, roots):
    """Use exp(2 weight) of slot sets, so every test is integral."""
    for i, n in enumerate(roots):
        b, c = [r.denominator for r in remainders[i:i+2]]
        skipped = b // gcd(b, n*n)
        acquired = n*n // gcd(b, n*n)
        removed = b // gcd(b, c)
        assert c * removed == b * acquired == n*n * skipped
        if remainders[i+1]:
            assert 4 * skipped >= n * removed
        if i+1 == len(roots):
            continue
        d = remainders[i+2].denominator
        v = roots[i+1]
        common = gcd(b, d)
        survivor = common // gcd(common, n*n)
        assert d * skipped * removed <= n*n * v*v * survivor**2
        assert b * d <= common**2 * n*n * v*v
        if remainders[i+2]:
            # From (5) and successive roots, exp(2 V_i) >= n^(1/4) d_i' / sqrt(32)
            # where d_i' = exp(2 d_i).
            assert 32**2 * survivor**4 >= n * removed**4


def check_subspace_product(remainders, roots, support):
    assert len(roots) == 12 and remainders[12] > 0
    r = remainders[0]
    D = lcm(r.denominator, *(n*n for n in roots))
    z = [D * r.numerator // r.denominator] + [D // (n*n) for n in roots]
    assert gcd(*z) == 1
    first_form = z[0] - sum(z[1:])
    assert first_form == D * remainders[12] > 0
    product = Q(first_form, supported_part(z[0], support))
    for coordinate in z[1:]:
        product *= coordinate // supported_part(coordinate, support)
    exact = remainders[12] * (D // supported_part(D, support))**13
    exact *= Q(supported_part(r.denominator, support),
               supported_part(r.numerator, support))
    for n in roots:
        exact /= (n // supported_part(n, support))**2
    assert product == exact
    outside = D // r.denominator
    outside //= supported_part(outside, support)
    assert product * roots[-1]**3 <= 4 * r.denominator**13 * outside**12


def check_constants():
    delta = Q(2, 3)**10
    assert 2*delta + Q(23,100)*2*(1-delta) < Q(1,2)
    assert 2*delta + Q(4,100)*2*(1-delta) < Q(1,8)
    assert Q(10,9)**10 * 9 < Q(139,100)**10
    assert Q(402,100)*Q(2,3)**11 < Q(5,100)
    assert 3 - 13*Q(5,100) - 24*Q(9,100) == Q(19,100) > Q(7,64)
    assert 60*13**2 + 6*7*13 == 10686
    # For separated starts the ratio of adjacent column ratios is
    # >= n^(1/4)/(4^(9/4) * 4), if n is the earlier next root.
    assert 2**200 > factorial(13)**4 * 4**13


def run():
    check_constants()
    cases = pairs = products = 0
    for q in range(12, 170):
        for p in range((q+19)//20, q//12 + 1):
            if gcd(p, q) > 1:
                continue
            remainders, roots = orbit(Q(p,q), 7)
            check_slots(remainders, roots)
            cases += 1
            pairs += len(roots) - 1
    for start in [Q(1,13), Q(1,17), Q(1,19), Q(2,29), Q(3,47)]:
        remainders, roots = orbit(start, 12)
        if len(roots) != 12 or not remainders[-1]:
            continue
        for support in [(), (2,), (2,3,5,7), (13,17,19,29,47)]:
            check_subspace_product(remainders, roots, support)
            products += 1
    assert cases >= 200 and products >= 12
    print("Exact margins passed")
    print("Input fractions:", cases)
    print("Consecutive root pairs:", pairs)
    print("Subspace product identities:", products)


if __name__ == "__main__":
    run()
