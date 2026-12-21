import math
import time
import flint
from flint import fmpz, fmpq

t0 = time.time()

def isqrt_fmpz(n: fmpz) -> fmpz:
    # Exact floor sqrt via flint
    return n.isqrt()

def greedy_sq_trace(num: int, den: int, max_steps: int = 35, max_bits: int = 250000):
    """Run exact upstream greedyUnitFractionRem {d | IsSquare d} on num/den."""
    x = fmpq(num, den)
    used = set()
    roots = []
    for step in range(max_steps):
        if x == 0:
            return True, roots, x
        p, q = x.numer(), x.denom()
        if q.bit_length() > max_bits:
            return False, roots, x
        # Smallest m >= 1 with m^2 >= q / p, m not in used
        # ceil(q / p) = (q + p - 1) // p
        target = (q + p - 1) // p
        m = target.isqrt()
        if m * m < target:
            m += 1
        if m == 0:
            m = fmpz(1)
        m_int = int(m) if m.bit_length() < 60 else None
        if m_int is not None:
            while m_int in used:
                m_int += 1
            used.add(m_int)
            m = fmpz(m_int)
        roots.append(m)
        x = x - fmpq(1, m * m)
    return (x == 0), roots, x

print("=== 1. Testing small denominators b <= 50 with inert prime odd valuation ===")
inert_primes = [3, 7, 11, 19, 23, 31, 43, 47]
pi2_6_m1 = math.pi**2 / 6.0 - 1.0

terminated_examples = []
escaped_count = 0
tested_count = 0

for b in range(3, 60):
    # check if b has odd valuation at some p = 3 mod 4
    tmp = b
    odd_inerts = []
    for p in inert_primes:
        v = 0
        while tmp % p == 0:
            tmp //= p
            v += 1
        if v % 2 == 1:
            odd_inerts.append((p, v))
    if not odd_inerts:
        continue
    for a in range(1, b):
        if math.gcd(a, b) != 1:
            continue
        if a / b >= pi2_6_m1 - 1e-12:
            continue
        tested_count += 1
        ok, roots, rem = greedy_sq_trace(a, b, max_steps=30, max_bits=200000)
        if ok:
            terminated_examples.append((a, b, odd_inerts, [int(r) for r in roots]))
        else:
            escaped_count += 1

print(f"Tested {tested_count} reduced rationals a/b in (0, pi^2/6-1) with b < 60 and Odd v_p(b) (p=3 mod 4):")
print(f"  Terminated within 200k bits: {len(terminated_examples)}")
print(f"  Escaped past 200k bits:      {escaped_count}")
for a, b, oin, rts in terminated_examples[:15]:
    print(f"  TERMINATED: {a}/{b} (inerts={oin}) -> len={len(rts)}, roots={rts}")

print("\n=== 2. Testing Pell-block exit rest(z) for odd z in 3..31 ===")
for z in range(3, 33, 2):
    # start 0 z = 1 / (z^2 - 1); exitRoot = z^3 - (z-1)//2
    # rest z = 1 / (z^4 * (z^2 - 1)) - 1 / exitRoot^2
    exit_root = z**3 - (z - 1) // 2
    rx = fmpq(1, z**4 * (z**2 - 1)) - fmpq(1, exit_root**2)
    ok, rts, rem = greedy_sq_trace(int(rx.numer()), int(rx.denom()), max_steps=15, max_bits=150000)
    print(f"  z={z:2d}, exitRoot={exit_root}: terminated={ok}, steps_run={len(rts)}, last_root_bits={rts[-1].bit_length()}")

print("\n=== 3. Testing backward splicing: can rest(z) - sum_{j=1}^r 1/m_j^2 hit 1/(4^h (w^2-1))? ===")
spliced = 0
for z in range(3, 41, 2):
    exit_root = z**3 - (z - 1) // 2
    rx = fmpq(1, z**4 * (z**2 - 1)) - fmpq(1, exit_root**2)
    # Run 4 steps and check if 1 / rx_step is of form 4^h (w^2 - 1) or even integer!
    cur = rx
    for s in range(5):
        p, q = cur.numer(), cur.denom()
        if p == 1:
            print(f"  UNIT HIT at z={z}, step={s}: 1/{q}")
            spliced += 1
        target = (q + p - 1) // p
        m = target.isqrt()
        if m * m < target:
            m += 1
        cur = cur - fmpq(1, m * m)
        if cur == 0 or cur.denom().bit_length() > 80000:
            break
print(f"Unit-numerator splicing hits across z=3..39 (5 post-exit steps): {spliced}")

print("\n=== 4. Testing generalized StrictOrbit on multiple seeds (1/3, 1/7, 1/12, 2^-87) ===")
def run_strict_orbit(A0: int, M0: int, steps: int = 18, max_bits: int = 250000):
    A = fmpz(A0)
    M = fmpz(M0)
    hits = 0
    max_g_ratio = 0.0
    for i in range(steps):
        if M.bit_length() > max_bits:
            return i, hits, M.bit_length(), max_g_ratio
        n = (M * M // A).isqrt() + 1
        # Check hit at i: A * (n-1)^2 == M^2
        if A * (n - 1) * (n - 1) == M * M:
            hits += 1
        A_next = A * n * n - M * M
        M_next = M * n
        n_next = (M_next * M_next // A_next).isqrt() + 1
        g = n.gcd(n_next - 1)
        ratio = g.bit_length() / max(1, n.bit_length())
        if ratio > max_g_ratio:
            max_g_ratio = ratio
        A, M = A_next, M_next
    return steps, hits, M.bit_length(), max_g_ratio

for label, A0, M0 in [("1/12 = 3/6^2", 3, 6), ("1/11 = 11/11^2", 11, 11), ("1/19 = 19/19^2", 19, 19), ("2^-87", 2, 2**44)]:
    st, hts, mbits, mgr = run_strict_orbit(A0, M0)
    print(f"  Seed {label:16s}: steps={st}, hits={hts}, final_M_bits={mbits}, max(bits(g_i)/bits(n_i))={mgr:.5f}")

print(f"\nElapsed: {time.time() - t0:.2f}s")
