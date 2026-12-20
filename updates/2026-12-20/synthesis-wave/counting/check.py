"""Finite replays for COUNTING.md, using only the Python standard library."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, log, prod


def primes_through(n):
    live = bytearray(b'\x01') * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if live[p]:
            live[p*p::p] = bytes((n - p*p)//p + 1)
    return [p for p in range(2, n+1) if live[p]]


SMALL_LIMIT = 10**8
PRIMES = primes_through(isqrt(SMALL_LIMIT))


@lru_cache(None)
def small_factors(n):
    assert 0 < n <= SMALL_LIMIT
    out = {}
    for p in PRIMES:
        if p*p > n:
            break
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            out[p] = e
    if n != 1:
        out[n] = 1
    return out


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def copies(p):
    return 4 if p == 2 else 3 if p % 4 == 3 else 2


def debt(a, b, p):
    """Return the layer count and the residue-based minimum number of copies."""
    t = valuation(b, p)
    e = (t+1)//2
    if t == 0:
        return 0, 0
    if t % 2:
        return e, 3 if p % 4 == 3 else 2
    u = a*(b//(p**t))
    if p == 2:
        return e, u % 4
    return e, 1 if pow(u, (p-1)//2, p) == 1 else 2


def exhaustive():
    stats = Counter()
    suites = [combinations(range(2, 18), k) for k in range(1,7)]
    suites.append([(3,9,18,72), (2,4,12,20,28)])
    for suite in suites:
        for ns in suite:
            a, b = 0, 1
            totals, maxima = Counter(), Counter()
            for n in reversed(ns):
                a, b = a*n*n + b, b*n*n
                g = gcd(a, b)
                a, b = a//g, b//g
                fs = small_factors(n)
                totals.update(fs)
                maxima |= Counter(fs)
                for p, maximum in maxima.items():
                    e, d = debt(a, b, p)
                    assert e <= maximum
                    assert d*e + copies(p)*(maximum-e) <= totals[p]
                    stats['prime checks'] += 1
                    if maximum > e > 0:
                        stats['higher levels'] += 1
                    if d == 2 and p % 4 == 1:
                        stats['double split'] += 1
                    if d == 3 and p == 2:
                        stats['dyadic three'] += 1
            stats['lists'] += 1
    assert stats['higher levels'] > 0
    print('Reduced-residue and reset tests', dict(stats))


def ordinary(a, b, count):
    roots, den = [], [b]
    while a and len(roots) < count:
        n = 1 + isqrt((b-1)//a)
        assert n*n*a >= b and (n-1)**2*a < b
        assert not roots or roots[-1] < n
        roots.append(n)
        a, b = a*n*n-b, b*n*n
        g = gcd(a, b)
        a, b = a//g, b//g
        den.append(b)
    return roots, den


def mass(roots, den, i, two):
    """Witness weight surviving past the current positive step(s), without factoring."""
    g = gcd(*den[i:i+2+two])
    best = 0.0
    threshold_met = False
    for s in range(i-1, i-11, -1):
        g = gcd(g, den[s+1])
        c = g // gcd(g, lcm(den[s], roots[i]**2))
        best = max(best, log(c)/(2*log(roots[s])))
        if two:
            threshold_met |= c**25 >= roots[s]**2
        else:
            threshold_met |= c**50 >= roots[s]**23
    return best, threshold_met


def sample():
    stats = Counter()
    by_step = {}
    worst = [1.0, 1.0]
    for q in PRIMES:
        if not 500 < q < 1000 or q % 4 != 3:
            continue
        stats['denominators'] += 1
        for a in range((q+19)//20, q//12 + 1):
            stats['inputs'] += 1
            roots, den = ordinary(a, q, 14)
            stats['stops by 14'] += den[-1] == 1
            for i in range(10, len(roots)-1):
                if den[i+2] == 1:
                    break
                stats['windows'] += 1
                for k in range(2):
                    best, ok = mass(roots, den, i, k)
                    stats['passed 0.04' if k else 'passed 0.23'] += int(ok)
                    worst[k] = min(worst[k], best)
            records = {}
            B = 1
            for j, n in enumerate(roots, 1):
                if n > SMALL_LIMIT:
                    break
                row = by_step.setdefault(j, Counter())
                row['seen'] += 1
                J = 1
                ds = []
                for p, v in small_factors(n).items():
                    if p == q or p % 4 != 3:
                        continue
                    level, seen = records.get(p, (0, 0))
                    if level and v >= level and seen <= 2:
                        ds.append(p**level)
                    if v > level:
                        records[p] = (v, 1)
                        J *= p**(v-level)
                    elif v == level:
                        records[p] = (v, seen+1)
                if ds:
                    row['paid'] += 1
                    row['reset'] += any(n % (z*p) == 0 for z in ds
                                         for p in small_factors(z))
                    row['no new inert'] += (J == 1)
                    row['half of cofactor'] += J**2 >= n//prod(ds)
                    row['nontrivial cofactor'] += n > prod(ds)
                    row['no new inert nontrivial'] += J == 1 and n > prod(ds)
                u = n//gcd(n,B)
                assert u % J == 0
                B = lcm(n,B)
                d2 = prod(p**v for p,(v,c) in records.items() if c == 1)
                d1 = prod(p**v for p,(v,c) in records.items() if c == 2)
                assert den[j] % (d1*d2)**2 == 0
                row['solitary'] += d2 > 1
                row['paired'] += d1 > 1
                row['inert log fraction'] += log(J)/log(n)
    print('Ordinary input sample', dict(stats))
    print('Smallest best relative weights %.6f %.6f' % tuple(worst))
    print('Exact ledgers for consecutive roots up to', SMALL_LIMIT)
    print('step seen solitary paired paid reset nontrivial no-new-on-nontrivial half mean-log-share')
    for j, row in sorted(by_step.items()):
        print(j, *[row[k] for k in ('seen','solitary','paired','paid','reset',
                                  'nontrivial cofactor','no new inert nontrivial',
                                  'half of cofactor')],
              '%.4f' % (row['inert log fraction']/row['seen']))


def endpoint():
    primes = primes_through(10**6)
    print('K  weighted-first/K weighted-second/K total/(3K)')
    for k in (100, 1000, 10000, 100000, 1000000):
        w = [0., 0.]
        if k <= 1000:
            s = sum(Fraction(1,n*n) for n in range(2,k+1))
            q = 1 << (2*k.bit_length()+1)
            x = Fraction(1+(s.numerator*q)//s.denominator,q)
            assert 0 < x-s < Fraction(1,(k+1)**2)
            r = x-s
        for p in primes:
            if p*p <= k:
                continue
            if p > k:
                break
            c = -sum(pow(j*j,-1,p) for j in range(1,k//p+1)) % p
            if not c:
                continue
            d = 1 if pow(c, (p-1)//2,p) == 1 else 2
            if k <= 1000:
                assert debt(r.numerator, r.denominator, p) == (1,d)
            w[0] += log(p)
            if d == 2:
                w[1] += log(p)
        print(k, '%.6f %.6f %.6f' % (w[0]/k,w[1]/k,sum(w)/(3*k)))


def delayed():
    print('Dyadic examples with joint 3 and 7 repayment')
    print('delay   s   u   terms   log2(q)   gcd(last pair)/2^s')
    for delay in (0, 1, 3, 6, 10):
        ns = [4,3 << 4,7 << 10]
        t = 14
        for _ in range(delay):
            t = (3*t+1)//2 + 1
            ns.append(1 << t)
        s = 21*((2*t+20)//21)
        u = 21*((2*s+20)//21) + 7
        ns.extend([21 << s, 21 << u])
        x = sum(Fraction(1,n*n) for n in ns)
        assert Fraction(1,20) < x < Fraction(1,12)
        assert x.denominator == 1 << (2*u)
        replay, den = ordinary(x.numerator, x.denominator, len(ns))
        assert replay == ns and den[-1] == 1
        assert all(z % 441 == 0 for z in den[3:-1])
        assert gcd(ns[-2],ns[-1]) == 21 << s
        print(delay, s, u, len(ns), 2*u, gcd(ns[-2],ns[-1]) >> s)

    # Same pair of debts with an extra split quotient at both payments.
    ns = [4, 3 << 3, 7 << 20, 1 << 40, 1 << 70, 1 << 120,
          105 << 210, 105 << 385]
    x = sum(Fraction(1,n*n) for n in ns)
    assert Fraction(1,20) < x < Fraction(1,12)
    assert x.denominator == 1 << 770
    replay, den = ordinary(x.numerator, x.denominator, len(ns))
    assert replay == ns and den[-1] == 1
    assert all(z % 441 == 0 for z in den[3:-1])
    base = lcm(1 << 385, *ns[:-2])
    assert all(n//gcd(n,base) == 5 for n in ns[-2:])
    print('Joint 3 and 7 repayment, split quotient 5, three delays, log2(q) = 770')


if __name__ == '__main__':
    exhaustive()
    sample()
    endpoint()
    delayed()
