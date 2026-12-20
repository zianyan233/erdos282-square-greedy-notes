"""Strict square-greedy replay. Run with python3 and python-flint 0.9.0."""
import csv
from pathlib import Path

from flint import fmpz as Z

OUT = Path(__file__).resolve().parent
LIMIT = 20_000
PRIMORIAL = Z.primorial_ui(LIMIT)
# Auxiliary divisors to make the fully factored prefixes fast to reproduce.
HINTS = {
    (1, 12): 233191727,
    (87, 2): 67819,
    (87, 4): 55163,
    (1, 14): 184527613,
    (1, 15): 8774001778939372930462891,
    (87, 5): 495865843827557636633267,
}


def remove(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return n, e


def small_factors(n):
    ans = {}
    for p, _ in n.gcd(PRIMORIAL).factor():
        assert p <= LIMIT and p.is_prime()
        n, ans[int(p)] = remove(n, p)
    assert n.gcd(PRIMORIAL) == 1
    return ans, n


def factors(n, exp, i):
    """Every factor up to LIMIT and, in the designated prefixes, all factors."""
    known, rem = small_factors(n)
    if i <= (16 if exp == 1 else 5):
        if (exp, i) in HINTS:
            p = Z(HINTS[exp, i])
            assert p.is_prime() and rem % p == 0
            rem, known[int(p)] = remove(rem, p)
        if rem.bit_length() <= 60:
            for p, e in rem.factor():
                assert p.is_prime()
                known[int(p)] = e
                rem //= p**e
        if rem > 1:
            assert rem.is_prime(), (exp, i, rem)
            known[int(rem)] = 1
            rem = Z(1)
    return known, rem


def dyadic_possible(s, val, unit):
    """Local feasibility for s terms. unit is the odd part modulo 8."""
    if s >= 5:
        return True
    # No s <= 4 has a primitive representation of zero mod 8.
    for E in range(max(0, (-val + 1)//2), (2-val)//2 + 1):
        y = (unit << (val+2*E)) % 8
        for c in range(1, s+1):
            for b in range(s-c+1):
                if E == 0 and c != s:
                    continue
                if E == 1 and c+b != s:
                    continue
                if (c+4*b) % 8 == y:
                    return True
    return False


def local(a, L, C):
    """r=a/L² is already known not to be a reciprocal square.
    Return the local lower bound and a two-summand obstruction, if found.
    """
    aodd, va = remove(a, 2)
    _, vl = remove(L, 2)
    val, unit = va - 2*vl, int(aodd % 8)
    if not dyadic_possible(2, val, unit):
        reason = 'dyadic'
    else:
        # C=(a,L²). A positive inert valuation in a/C is forbidden.
        nums, cofactor = small_factors(a//C)
        p = next((p for p in nums if p % 4 == 3), None)
        bad_C = next((p for p,e in C.factor() if p % 4 == 3 and e % 2), None)
        a3, va3 = remove(a, 3)
        _, vl3 = remove(L, 3)
        if bad_C:
            reason = f'odd-den-{bad_C}'
        elif p:
            reason = f'num-{p}'
        elif cofactor % 4 == 3:
            reason = 'num-mod4'
        elif va3 == 2*vl3 and a3 % 3 == 1:
            reason = 'unit-3'
        elif cofactor == 1:
            reason = 'possible'
        else:
            reason = 'unresolved'
    k = 2 if reason in ('possible', 'unresolved') else 3
    while not dyadic_possible(k, val, unit):
        k += 1
    return k, reason, val, unit


def shared(v, k, M):
    """Is v=k/gcd(k,M)? Avoid a second large gcd on easy failures."""
    if k % v:
        return False
    d = k//v
    return M % d == 0 and v.gcd(M//d) == 1


def example():
    P, Q = Z(1939857), Z(2)**24
    L = 3*(2**12)
    a = 9*P-Q
    assert 4*P < Q < 9*P and a == 681497 and a.is_prime()
    n = (L*L//a).isqrt()+1
    g = n.gcd(L)
    u, v = L//g, n//g
    G = a.gcd(u*u)
    H, delta = g*g*G, v*v - (u*u) % (v*v)
    b = a*v*v-u*u
    k = ((L*v)**2//b).isqrt()
    assert (n,k,g,u,v,G,H,delta,b) == (15,120,3,4096,5,1,9,9,260209)
    assert shared(v,k,Z(L)) and n % 3 == k % 3 == 0
    T = Z(3)
    assert L % T == H % (T*T) == (u*u+T*T) % (v*v) == 0
    assert g % T == 0 and T.gcd(u*v) == 1
    assert H // 3**2 < delta
    assert b*k*k < (L*v)**2 < b*(k+1)**2
    print('Dyadic false positive at 1939857/2^24 checked.')


def replay(exp, length, label):
    a, L = Z(2), Z(2)**((exp+1)//2)
    # L tracks the lcm with 2^ceil(exp/2). The product history is L*mult.
    mult, prev, peak, rows = Z(1), Z(1), {}, []
    threshold = (L*L//a).isqrt()
    unseen_count, unseen_inert_min = 0, 0
    stable = 67 if exp == 1 else 1151
    for i in range(length+1):
        assert a > 0 and threshold*threshold*a <= L*L
        deleted_equality = (exp == 1 and i == 1)
        assert (threshold*threshold*a == L*L) == deleted_equality
        d = a.gcd(L)
        C = d * (a//d).gcd(d)  # gcd(a,L²)
        assert C.bit_length() < 50
        if deleted_equality:
            lin, why, dyad_v, dyad_u = 1, 'reciprocal-deleted', -2, 1
            assert a == 1 and L == 2
        else:
            lin, why, dyad_v, dyad_u = local(a,L,C)
        v3 = remove(a,3)[1] - 2*remove(L,3)[1]
        D2, D1, extra = 1, 1, 1
        for p, (e,c) in peak.items():
            if p % 4 != 3:
                continue
            if c < 3:
                assert a % p != 0
            if c == 1:
                assert a.jacobi(p) == -1
                D2 *= p**e
            elif c == 2:
                D1 *= p**e
            if c >= 2 and a.jacobi(p) == -1:
                extra *= p**e
        if i >= (9 if exp == 1 else 1):
            assert D2 % stable == 0
        row = dict(i=i, last_bits=prev.bit_length() if i else 0, L_bits=L.bit_length(),
                   v2_r=dyad_v, unit2_mod8=dyad_u, v3_r=v3, C=C, D2_known=D2, D1=D1,
                   extra_known=extra, unresolved_roots=unseen_count,
                   unresolved_3mod4=unseen_inert_min,
                   D2_bits_lower=(D2*(LIMIT+1)**unseen_inert_min).bit_length(),
                   local_min_lower=lin, pair_local=why)
        rows.append(row)
        if i == length:
            break
        # For the first few half-seed steps, roots have to skip deleted terms.
        n = max(prev+1, threshold+1)
        assert n*n*a > L*L
        if i >= (6 if exp == 1 else 0):
            assert n == threshold+1
        g = L.gcd(n)
        u, v = L//g, n//g
        G = C.gcd(u*u)
        H, delta = g*g*G, v*v - (u*u) % (v*v)
        b, J = a*v*v-u*u, L*v
        assert b >= delta > 0
        k = (J*J//b).isqrt()
        assert b*k*k <= J*J < b*(k+1)**2
        assert (b*k*k == J*J) == (exp == 1 and i == 0)
        if b*k*k == J*J:
            assert k == n  # reciprocal threshold is already deleted
        if i >= (6 if exp == 1 else 0):
            assert k > n
        if exp == 1 and i == 6:
            assert a == 151 and L == 660 and n == 54
        # n/gcd(n,L*mult) = v/gcd(v,mult) since (u,v)=1.
        vprod = v//v.gcd(mult)
        row.update(next_g=g, H=H, delta_bits=delta.bit_length(),
                   gate_fails=int(H < delta), known_D2_missed=int(g % D2 != 0),
                   quotient_equal_lcm=int(shared(v,k,L)),
                   quotient_equal_product=int(shared(vprod,k,L*mult)))
        if i >= (9 if exp == 1 else 1):
            assert g % stable
        if exp == 87:
            assert dyad_v == -87 and g % 2**44
        fac, rem = factors(n,exp,i+1)
        # Every repeated prime divides g at a repeated occurrence. Thus no
        # unknown cofactor prime ever occurs twice in the replayed prefix.
        assert small_factors(g)[1] == 1
        if rem != 1:
            unseen_count += 1
            unseen_inert_min += int(rem % 4 == 3)
        row.update(next_factors=' '.join(f'{p}^{e}' for p,e in sorted(fac.items())),
                   next_residual_bits=rem.bit_length() if rem > 1 else 0,
                   next_residual_mod4=int(rem % 4))
        for p,e in fac.items():
            E,c = peak.get(p,(0,0))
            if e > E:
                peak[p] = (e,1)
            elif e == E:
                peak[p] = (e,c+1)
        a,L,mult,prev,threshold = b,J,mult*g,n,k
    if exp == 87:
        assert (dyad_v,v3,D1,extra,lin) == (-87,-1,47,329,3)
    else:
        assert (dyad_v,dyad_u,v3,D1,extra,lin) == (-12,7,-5,7037,31,4)
    bound = length+rows[-1]['local_min_lower']
    for row in rows:
        row['remaining_lower'] = bound-row['i']
    with (OUT/f'{label}.csv').open('w') as file:
        w = csv.DictWriter(file, fieldnames=rows[0].keys(), lineterminator='\n')
        w.writeheader()
        w.writerows(rows)
    start = 6 if exp == 1 else 0
    body = rows[start:-1]
    print(f'1/2^{exp}: {length} positive roots, last has {prev.bit_length()} bits.')
    print(f'  Complete D2 through cut {next(t["i"] for t in rows if t["unresolved_roots"])-1}, complete D1 throughout.')
    print('  Final D2 known bits, D1, unresolved cofactors, 3 mod 4 among them:',
          D2.bit_length(),D1,unseen_count,unseen_inert_min)
    print(f'  D2 bits lower bound including unresolved residues: {rows[-1]["D2_bits_lower"]}.')
    print(f'  Verified pair cuts {start}..{length-1}.')
    for field in ('gate_fails','known_D2_missed','quotient_equal_lcm','quotient_equal_product'):
        print(f'  {field}: {sum(t[field] for t in body)}/{len(body)}')
    print(f'  At cut {length}: v2(r)={dyad_v}, odd unit mod 8={dyad_u}, v3(r)={v3}, pair test={why}.')
    print(f'  Any termination has length >= {bound}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    example()
    replay(1,41,'half')
    replay(87,30,'power87')
