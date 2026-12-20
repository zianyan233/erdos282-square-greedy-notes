"""Finite checks at the first remainder strictly below 1/q."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from flint import fmpz


def factors(n):
    return {int(p): int(e) for p,e in fmpz(n).factor()}


def trial(p, q, ignored, counts):
    r = F(p, q)
    word = []
    while q*r >= 1:
        x = 1+isqrt((r.denominator-1)//r.numerator)
        assert not word or x > word[-1]+1
        r -= F(1, x*x)
        word.append(x)
    assert 0 <= r < F(1, q)
    X = word.pop()
    assert X <= 1+isqrt(q-1)
    assert prod(word) <= X*X*4**len(word)
    earlier = Counter(factors(prod(word)))
    xf, rem = factors(X), factors(r.denominator)
    D = prod(a**e for a,e in rem.items() if a not in ignored)
    J = prod(a**e for a,e in earlier.items() if a not in ignored and e >= 2)
    K = B = U = R = 1
    edges = {}
    for a,e in earlier.items():
        if a in ignored or e >= 2:
            continue
        h = xf.get(a, 0)
        v = rem.get(a, 0)
        if h == 1 and v < 2:
            K *= a
            k, = (n for n in word if not n % a)
            m, b = edges.get(k, (1, 1))
            edges[k] = (m*a, b*(a if v else 1))
            B *= a if v else 1
            counts['one' if v else 'two'] += 1
        else:
            assert v == 2*max(1, h)
            U *= a
            if h:
                R *= a
    xrest = prod(a**e for a,e in xf.items() if a not in ignored and earlier[a] < 2)
    assert xrest % (K*R) == 0
    Z = xrest//R
    assert Z % K == 0 and K % B == 0
    assert prod(word) % (J*K*U) == 0
    assert D % (U**2 * (Z//K)**2 * B) == 0
    for n,(m,b) in edges.items():
        assert ((X//m)**2+(n//m)**2) % (m*m//b) == 0
    if q & (q-1) == 0:
        k = q.bit_length()-1
        loss = k-rem.get(2, 0)
        if loss > 0:
            assert X*X == q
            assert (p-1) % 2**min(loss, max(0, k-2*max((factors(n).get(2,0) for n in word), default=0))) == 0
            counts['dyadic drop'] += 1
    counts['inputs'] += 1


def stars():
    tests = 0
    for m in range(1,5):
        options = [(w,b) for w in range(1,4) for b in range(w+1)]
        for labels in product(options, repeat=m):
            k = sum(w for w,_ in labels)
            b = sum(y for _,y in labels)
            for z in [k, k+1, k*2, k*4]:
                best = max(w for w,_ in labels)
                for mask in range(1<<m):
                    u = v = 0
                    for i, (w,y) in enumerate(labels):
                        if mask>>i & 1:
                            u += w
                            v += 2*w-y
                    best = max(best, min(v,z-u))
                assert 4*best >= min(2*z-b, 8*k-4*b)
                tests += 1
    print('First-cut star profiles', tests)


if __name__ == '__main__':
    assert __debug__
    counts = Counter()
    for q in [2**k for k in range(6,18)]+[3**9, 65537, 65539, 97*331, 7*13*17*23]:
        ignored = {2, *factors(q)}
        for p in range((q+19)//20, q//12+1):
            if gcd(p,q) == 1:
                trial(p,q,ignored,counts)
    assert counts['one'] and counts['two'] and counts['dyadic drop']
    print('First-cut decompositions', dict(counts))
    stars()
