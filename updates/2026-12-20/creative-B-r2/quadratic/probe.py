"""Reproduce from the repository root with uv run --no-project --with gmpy2==2.3.2 python quadratic/probe.py."""
from collections import Counter
from pathlib import Path
from csv import DictWriter
from math import factorial

import gmpy2 as g
from gmpy2 import gcd, isqrt, is_square, mpq, mpz

outdir = Path(__file__).resolve().parent
PLACES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v, n


def hilbert(a, b, p):
    i, u = valuation(a, p)
    j, v = valuation(b, p)
    if p == 2:
        return (-1) ** (((u - 1) * (v - 1) // 4 + i * (v * v - 1) // 8
                         + j * (u * u - 1) // 8) % 2)
    return (-1) ** ((i * j * (p - 1) // 2) % 2) * g.legendre(u, p) ** (j % 2) * g.legendre(v, p) ** (i % 2)


def sqdivisor(n):
    """Maximum d with d²|n. Only applied to tiny gcds and known input denominators."""
    n = mpz(n)
    p = mpz(2)
    d = mpz(1)
    while p * p <= n:
        if is_square(n):
            return d * isqrt(n)
        assert p < 10**6
        v, n = valuation(n, p)
        d *= p ** (v // 2)
        p = p + 1 if p == 2 else p + 2
    return d


def reduce_form(a, b, c):
    """Gauss reduction with |b| <= a <= c and b >= 0 on ties."""
    disc = b * b - 4 * a * c
    assert a > 0 and disc < 0
    while True:
        q = (a - b) // (2 * a)
        b, c = b + 2 * a * q, c + b * q + a * q * q
        if a <= c:
            if a == c and b < 0:
                b = -b
            assert -a < b <= a <= c and b * b - 4 * a * c == disc
            return a, b, c
        a, b, c = c, -b, a


def cf_status(a, m, e):
    """Whether m/e is a convergent of sqrt(a). Also test Legendre's 1/(2e²) bound."""
    gap = a * e * e - m * m
    assert gap > 0
    if is_square(a):
        return "rational"
    if gap * gap >= 4 * a:
        return "excluded"
    rr = isqrt(a)
    p, q, t = 0, 1, rr
    h0, h1, k0, k1 = 0, 1, 1, 0
    while k1 <= e:
        h0, h1 = h1, t * h1 + h0
        k0, k1 = k1, t * k1 + k0
        if k1 == e and h1 == m:
            return "legendre" if (2 * gap * e - m) ** 2 < a * e * e else "convergent"
        p = t * q - p
        q = (a - p * p) // q
        t = (rr + p) // q
    return "other"


def atancf(k, terms):
    return sum((mpq((-1)**i, (2*i + 1) * k**(2*i + 1)) for i in range(terms)), mpq(0))


def near_upper():
    # Alternating estimates and Machin's identity give a certified lower endpoint approximation.
    pi_lo = 16 * atancf(5, 66) - 4 * atancf(239, 23)
    pi_hi = 16 * atancf(5, 67) - 4 * atancf(239, 22)
    d = 10**80
    bound = mpq(((pi_lo * pi_lo / 6 - 1) * d) // 1, d)
    assert 0 < pi_lo * pi_lo / 6 - 1 - bound < mpq(1, d)
    assert pi_hi * pi_hi / 6 - 1 - bound < mpq(1, d)
    return bound


def next_root(r, previous):
    assert r > 0
    return max(previous + 1, isqrt((r.denominator - 1) // r.numerator) + 1)


def probe(label, x, nterms, role, rows):
    r = mpq(x)
    f = sqdivisor(r.denominator)
    M = r.denominator // f
    a = r.numerator * (r.denominator // (f * f))
    prev = 0
    for i in range(nterms):
        assert mpq(a, M * M) == r
        n = max(prev + 1, isqrt((M * M - 1) // a) + 1)
        assert n == next_root(r, prev)
        assert n > prev and a * n * n >= M * M
        assert n == prev + 1 or a * (n - 1)**2 < M * M
        common = gcd(n, M)
        e, m = n // common, M // common
        delta = a * e * e - m * m
        r -= mpq(1, n * n)
        record = dict(role=role, seed=label, index=i, n_bits=n.bit_length(), n_mod_1000000007=n % 1000000007,
                      n_exact=n if n.bit_length() <= 128 else "", a_bits=a.bit_length(), a_mod_8=a % 8,
                      a_mod_9=a % 9, v2a=valuation(a, 2)[0], v3a=valuation(a, 3)[0], common=common)
        if not delta:
            assert not r and a == 1 and M == n
            rows.append(dict(record, status="zero"))
            return
        d = sqdivisor(gcd(delta, common * common))
        b, N = delta // (d * d), M * e // d
        assert a * e * e == m * m + b * d * d and mpq(b, N * N) == r
        assert gcd(m, e) == gcd(d, m * e) == gcd(b, e) == 1
        assert all(hilbert(a, -b, p) == 1 for p in PLACES)
        checks = 0
        for p in PLACES[1:]:
            if b % p == 0 and a % p != 0:
                assert g.legendre(a, p) == 1
                checks += 1
            if a % p == 0 and b % p != 0:
                assert g.legendre(-b, p) == 1
                checks += 1
            if b == 1 and p % 4 == 3:
                assert (a * e) % p
        if b == 1:
            assert e % 2 and a % 4
        cl = "even-e"
        if e % 2:
            k = (m * g.invert(d, e * e)) % (e * e) if e > 1 else 0
            assert gcd(e, 2 * k) == 1 and (k * k + b) % (e * e) == 0
            A, B, C = e * e, 2 * k, (k * k + b) // (e * e)
            u = (m - k * d) // (e * e)
            assert A * u * u + B * u * d + C * d * d == a
            assert gcd(u, d) == 1
            if e.bit_length() <= 2048:
                reduced = reduce_form(A, B, C)
                cl = "principal" if reduced == (1, 0, b) else "nonprincipal"
            else:
                cl = "unreduced"
        # First Newton / Padé approximation above sqrt(a), with exact error identity.
        num, den = a * e * e + m * m, 2 * m * e
        assert num * num - a * den * den == delta * delta
        rows.append(dict(record, status="positive", cancel=d, b_bits=b.bit_length(), b_mod_8=b % 8,
                         b_mod_9=b % 9, v2b=valuation(b, 2)[0], v3b=valuation(b, 3)[0],
                         hilbert_plus=len(PLACES), legendre_checks=checks, form=cl,
                         cf=cf_status(a, m, e), last_pair=int(b == 1)))
        prev, a, M = n, b, N
    assert role != "terminator"


def pell_demo():
    # First example uses the full modulus prescribed in the proof.
    # Here s=1/4, x=1/2, B=2, A=1, D=1 and m=2, hence H=8.
    X, Y = 3, 2
    while (X % 8, Y % 8) != (1, 0):
        X, Y = X*3 + 4*Y, 2*X + 3*Y
    assert X**2 - 2*Y**2 == 1
    T, W = X + 2*Y, X + Y
    y = mpq(1, 4) + mpq(1, (2*T)**2)
    assert y == mpq(1, 2)*mpq(W, T)**2 and y.denominator == 2*T*T
    assert next_root(y, 0) == 2 and next_root(y-mpq(1,4),2) == 2*T
    assert (y-mpq(1,4)).denominator == 4*T*T
    print("Pell one-step example", "x = 1/2, y =", y, "roots", 2, 2*T, "modulus 2")

    # Original s = 1/4, x = 3/8. D=2, so two new reciprocal squares must be appended.
    c, A, W, B, modulus = 6, 4, 1, 4, 2
    x = mpq(c, B * B)
    s = mpq(A, B * B)
    D, U, R, L = c - A, 1, 0, B
    roots = [2]
    for j in range(D, 0, -1):
        H = modulus * B * B * factorial(D) * U
        d = c * A
        assert c * W * W == A + j and not is_square(d)
        if j == 2:
            X0, Y0 = 5, 1
        else:
            X0, Y0 = 2 * c * W * W - 1, 2 * W
        assert X0 * X0 - d * Y0 * Y0 == 1
        X, Y = X0, Y0
        while (X % H, Y % H) != (1, 0):
            # The full modulus of the paper proof is a sufficient condition.
            # For this example check coprimality directly after the last step.
            if j == 1 and X % (modulus * B * B * factorial(D)) == 1 and Y % (modulus * B * B * factorial(D)) == 0:
                break
            X, Y = X * X0 + d * Y * Y0, X * Y0 + X0 * Y
        assert X * X - d * Y * Y == 1
        T, W = X + c * W * Y, X * W + A * Y
        assert T > 1 and T % (modulus * B * B * factorial(D)) == 1
        A, L, U, R = A * T * T + 1, L * T, U * T, R * T * T + 1
        assert c * W * W == A + j - 1
        roots.append(L)
    y = s + mpq(R, L * L)
    assert y == x * mpq(W, U)**2 and y < x
    assert gcd(U, R) == 1 and U % (modulus * B * B) == 1
    assert (D * U * U - R) % (modulus * B * B) == 0
    assert y.numerator == x.numerator * W * W
    for p in [mpq(0), mpq(1, 4)]:
        assert (x - p).denominator * U * U == (y - p).denominator
        assert ((x - p).numerator - (y - p).numerator) % modulus == 0
    r, prev = y, 0
    for n in roots:
        assert n == next_root(r, prev)
        r -= mpq(1, n * n)
        prev = n
    assert r == 0
    print("Pell two-step example", "x =", x, "roots in bits", [n.bit_length() for n in roots],
          "positive square ratio verified", "modulus", modulus)


def main():
    rows = []
    edge = near_upper()
    print("Certified lower boundary approximation", edge)
    samples = {"1/2":mpq(1, 2), "1/3":mpq(1, 3), "2/3 (outside)":mpq(2, 3),
               "1/5":mpq(1, 5), "3/5":mpq(3, 5), "2/7":mpq(2, 7),
               "1/7":mpq(1, 7), "1/11":mpq(1, 11), "5/13":mpq(5, 13),
               "7/17":mpq(7, 17), "upper minus one":edge, "upper":1 + edge,
               "1 + 1/2":mpq(3, 2), "1 + 1/3":mpq(4, 3),
               "1 + 10^-80":1 + mpq(1, 10**80), "1/25 + 10^-79":mpq(1, 25) + mpq(1, 10**79)}
    for label, x in samples.items():
        probe(label, x, 26, "orbit", rows)
    for k in range(4, 21):
        for offset in (1, 3, 5):
            roots = [k, k*k + offset, k**4 + 15 * k**2 + offset]
            roots.append(roots[-1]**2 + k + offset)
            s = sum((mpq(1, n*n) for n in roots), mpq(0))
            probe(" ".join(map(str, roots)), s, 4, "terminator", rows)
    keys = list(dict.fromkeys(k for row in rows for k in row))
    with (outdir / "orbits.csv").open("w", newline="") as out:
        writer = DictWriter(out, fieldnames=keys, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    for role in ("orbit", "terminator"):
        group = [r for r in rows if r["role"] == role]
        print(role, "rows", len(group), "seeds", len(set(r["seed"] for r in group)),
              "terminal seeds", [r["seed"] for r in group if r["status"] == "zero" and role == "orbit"])
        for key in ("status", "form", "cf"):
            print(key, dict(Counter(r[key] for r in group if key in r)))
        print("Hilbert +1 tests", sum(r.get("hilbert_plus", 0) for r in group),
              "Legendre tests", sum(r.get("legendre_checks", 0) for r in group))
    pell_demo()


if __name__ == "__main__":
    main()
