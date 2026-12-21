"""
Bounded FLINT experimental suite for Lane 2 (Erdos #282 Square Variant):
1. Non-rational-map constructive disproof search:
   - Non-square-ratio Sylvester unit-fraction reciprocal-square chains (d | n^4, d non-square)
   - Even-z Pell exit identity & variable-block-length splicing audit
2. Multi-seed StrictOrbit & Inert-Orbit Mod-p Sparsity audit up to 400,000 bits
3. Independent numerical verification of all SqInertUpstream laws on terminating inputs
"""

import math
import time
from flint import fmpz, fmpq

MAX_FLINT_BITS = 340000


def is_sq(k: int) -> bool:
    r = math.isqrt(k)
    return r * r == k


def small_divs_of_n4(n: int, limit: int):
    tmp = n
    pf = {}
    p = 2
    while p * p <= tmp:
        while tmp % p == 0:
            pf[p] = pf.get(p, 0) + 4
            tmp //= p
        p += 1
    if tmp > 1:
        pf[tmp] = pf.get(tmp, 0) + 4
    divs = [1]
    for p, e in pf.items():
        new_divs = []
        pe = 1
        for _ in range(e + 1):
            for dv in divs:
                if dv * pe <= limit:
                    new_divs.append(dv * pe)
            pe *= p
        divs = new_divs
    return divs


def greedy_sq_trace(num: int, den: int, max_steps: int = 35, max_bits: int = 300000):
    x = fmpq(num, den)
    used = set()
    roots = []
    for _ in range(max_steps):
        if x == 0:
            return True, roots, x
        p, q = x.numer(), x.denom()
        if q.bit_length() > max_bits:
            return False, roots, x
        target = (q + p - 1) // p
        m = target.isqrt()
        if m * m < target:
            m += 1
        if m == 0:
            m = fmpz(1)
        if m.bit_length() < 60:
            mi = int(m)
            while mi in used:
                mi += 1
            used.add(mi)
            m = fmpz(mi)
        roots.append(m)
        x = x - fmpq(1, m * m)
    return (x == 0), roots, x


def main():
    t0 = time.time()
    print("=== 1A. Non-Square-Ratio Sylvester Unit-Fraction Chain Decay (n < 12000) ===")
    c1 = 0
    c2 = 0
    c3 = 0
    c4 = 0
    examples_3 = []
    for n in range(2, 12000):
        for d in small_divs_of_n4(n, 2 * n - 2):
            if is_sq(d):
                continue
            c1 += 1
            B0 = n * n - d
            B1 = (n * n * B0) // d
            n1 = math.isqrt(B1)
            if n1 * n1 == B1:
                continue
            n1 += 1
            d1 = n1 * n1 - B1
            if is_sq(d1) or (n1**4) % d1 != 0:
                continue
            c2 += 1
            B2 = (n1 * n1 * B1) // d1
            n2 = math.isqrt(B2)
            if n2 * n2 == B2:
                continue
            n2 += 1
            d2 = n2 * n2 - B2
            if is_sq(d2) or (n2**4) % d2 != 0:
                continue
            c3 += 1
            examples_3.append((n, d, n1, d1, n2, d2))
            B3 = fmpz(n2 * n2) * fmpz(B2) // fmpz(d2)
            n3 = B3.isqrt()
            if n3 * n3 == B3:
                continue
            n3 += 1
            d3 = n3 * n3 - B3
            if d3.isqrt() ** 2 != d3 and (n3**4) % d3 == 0:
                c4 += 1

    print(f"  1-step non-square transitions: {c1}")
    print(f"  2-step non-square transitions: {c2}")
    print(f"  3-step non-square transitions: {c3} -> {examples_3}")
    print(f"  4-step non-square transitions: {c4}")
    assert c4 == 0, "Unexpected 4-step non-square unit chain!"

    print("\n=== 1B. Even-z Pell Exit Halving Identity Verification (z = 2u, u = 1..20) ===")
    for u in range(1, 21):
        z = 2 * u
        lhs = fmpq(1, z**4 * (z**2 - 1)) - fmpq(1, (8 * u**3 - u) ** 2)
        rhs = fmpq(1, 16 * u**4 * (4 * u**2 - 1) * (8 * u**2 - 1) ** 2)
        assert lhs == rhs
    print("  Verified exact identity 1/((2u)^4((2u)^2-1)) - 1/(8u^3-u)^2 = 1/(16 u^4 (4u^2-1)(8u^2-1)^2) for u=1..20.")

    print("\n=== 2. Inert-Prime StrictOrbit Sparsity & Overlap Audit (up to 400k bits) ===")
    primes_inert = [31, 43, 47, 59, 67, 71, 79, 83]
    for p in primes_inert:
        A = fmpz(p)
        M = fmpz(p)
        mult_indices = []
        overlap_holds = 0
        steps_done = 0
        for i in range(28):
            if M.bit_length() > MAX_FLINT_BITS:
                break
            n = (M * M // A).isqrt() + 1
            assert A * (n - 1) * (n - 1) < M * M, "Unexpected boundary hit!"
            if n % p == 0:
                mult_indices.append(i)
            A_next = A * n * n - M * M
            M_next = M * n
            if M_next.bit_length() > 480000:
                break
            n_next = (M_next * M_next // A_next).isqrt() + 1
            hist = n.gcd(M)
            g = n.gcd(n_next - 1)
            if n % (hist * g) == 0 and hist * g >= n:
                overlap_holds += 1
            A, M = A_next, M_next
            steps_done = i + 1
        assert len(mult_indices) <= 1
        print(
            f"  p={p:2d}: certified T={steps_done:2d} steps (final M bits={M.bit_length():6d}), "
            f"p|n_i at {mult_indices}, overlap_divisibility_events={overlap_holds}"
        )

    print("\n=== 3. Stress-Testing SqInertUpstream Laws on Terminating Greedy Inputs ===")
    # Check 1/6 mod-9 2+1 split rigidity
    ok6, rts6, _ = greedy_sq_trace(1, 6)
    assert ok6 and [int(r) for r in rts6] == [3, 5, 9, 18, 90]
    L6 = 90
    top6 = [r for r in [3, 5, 9, 18, 90] if r % 9 == 0]
    sq_mod9 = [((L6 // r) ** 2) % 9 for r in top6]
    print(f"  x=1/6 -> roots={[int(r) for r in rts6]}, top_3={top6}, (L/n)^2 mod 9 = {sq_mod9} (2+1 split!)")
    assert top6 == [9, 18, 90] and sum(sq_mod9) % 9 == 0 and len(set(sq_mod9)) == 2

    # Construct an explicit terminating small input in (0, 1/16) with odd inert + 7 mod 8 dyadic debt!
    # Wait: test small terminating inputs from spaced reciprocal-square sums:
    # Take roots [6, 12, 24, 96] -> sum = (256 + 64 + 16 + 1) / 9216 = 337 / 9216? Let's check greedy!
    # Wait: 6^3 = 216 < 3 * 12^2 = 432; 12^3 = 1728 vs 3 * 24^2 = 1728 (4 * 24^2 = 2304).
    # Take roots [6, 18, 108, 1944]:
    test_sets = [
        [6, 15, 45, 270, 8100],
        [8, 28, 168, 3528, 296352],
        # Joint dyadic 7-mod-8 (e20=2) + multi-inert (v_3=1, v_7=1) example in (0, 1/16):
        [10, 84, 84 * 17, 84 * 17 * 1333],
    ]
    for s_cand in test_sets:
        val = sum((fmpq(1, r * r) for r in s_cand), fmpq(0, 1))
        ok, rts, _ = greedy_sq_trace(int(val.numer()), int(val.denom()))
        rts_int = [int(r) for r in rts]
        assert ok and rts_int == s_cand, (s_cand, rts_int)
        a, b = int(val.numer()), int(val.denom())
        M = max(rts_int)
        v2 = (b & -b).bit_length() - 1
        odd_b = b >> v2
        mod8_sig = (a * odd_b) % 8
        print(
            f"  Verified terminating small greedy trace a/b (b={b}, v2={v2}, a*odd(b)%8={mod8_sig}) "
            f"-> {rts_int} (max={M})"
        )
        for p in [3, 7]:
            tmp, vp = b, 0
            while tmp % p == 0:
                tmp //= p
                vp += 1
            if vp % 2 == 1:
                e0 = (vp + 1) // 2
                assert p ** (9 * e0) < 243 * (M**4)
                if val < fmpq(1, (p**e0) ** 2):
                    assert 2 * (p ** (9 * e0)) < (M**4)
                    print(f"    Sharp 2 * ({p}^{e0})^9 = {2 * p**(9*e0)} < M^4 = {M**4} PASSED!")

    print(f"\nAll bounded experiments and assertions passed in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
