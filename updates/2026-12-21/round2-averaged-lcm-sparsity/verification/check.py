"""Independent finite checks. No search is treated as a decision of an infinite run."""
import math
import sys

import flint
from flint import fmpz

if not __debug__:
    raise RuntimeError("assertions required")


def grow(x):
    return 2 * x * x - 1


def shape_data(b, m):
    z = (1 << b) * m
    for _ in range(b):
        z = grow(z)
    e = z ** 3 - (z - 1) // 2
    return z, e, 4 * z ** 4 * (z - 1) * e ** 2


def check_sieve(D):
    N = 2592 * D ** 2
    V = D * D * N
    # Exact sieve on both linear factors for small moduli.
    keep = bytearray([1]) * N
    bound = math.isqrt(2 * V)
    for a in range(3, bound + 1):
        if math.gcd(a, D) > 1:
            continue
        M = a * a
        for slope, offset in ((D, 1), (D // 2 * D, 1 + D // 2)):
            first = (-pow(slope, -1, M) * offset - N) % M
            count = len(range(first, N, M))
            assert count <= N // M + 1
            keep[first::M] = bytes(count)
    cprev = 0
    for i in range(N):
        left = 1 + D * (N + i)
        right = 1 + D // 2 * left
        v, c = 1 + D * left, left * right
        assert V < v <= 2 * V and v * v - 1 == 2 * D * c
        assert math.gcd(c, D) == 1 and math.gcd(left, right) == 1
        assert cprev < c <= V ** 2
        cprev = c
        if i % 499 == 0:
            def sf(t):
                return all(t % (s*s) for s in range(2, math.isqrt(t) + 1))
            assert bool(keep[i]) == (sf(left) and sf(right))
    assert N <= 18 * sum(keep)
    print("sieve D", D, "N", N, "survivors", sum(keep))


def packet(v, j):
    # Every step below uses an exact reciprocal integer as the incoming value.
    u = fmpz(1 << j)
    v = fmpz(v)
    q = u*u*(v*v-1)
    Q, a, t = q, u, v
    roots = []
    for _ in range(j):
        n = a*t
        assert (n-1)**2 < Q < n*n
        roots.append(n)
        a //= 2
        t = grow(t)
        new = a*a*(t*t-1)
        assert (n*n-Q)*new == Q*n*n
        Q = new
    w = t
    for n in (w,w*w):
        assert (n-1)**2 < Q < n*n
        roots.append(n)
        new, rem = divmod(Q*n*n,n*n-Q)
        assert rem == 0
        Q = new
    assert Q == w**4 * (w*w-1)
    assert w.gcd(q) == 1 and w >= v**int(u)
    assert w*w > q*v**int(u)
    assert all(a**3 < 4*b*b for a,b in zip(roots, roots[1:]))
    return q, w, Q, roots


def relaxed_padding(v, j):
    q,w,Q,roots = packet(v, j)
    n = 4*q*math.prod(roots)
    h = n+1
    added = [n*h**r for r in (0,1,3,7)]
    word = roots+added
    L = word[-1]
    assert all(L % t == 0 for t in word)
    assert all(a**3 < 4*b*b for a,b in zip(word, word[1:]))
    assert L % (w*w) == 0 and L % q == 0
    assert all((L//t).gcd(q) == 1 for t in added)
    assert all((L//t) % q == 0 for t in roots)
    S = sum((L//t)**2 for t in word)
    B = L*L//q
    assert 0 < B-S and (B-S)*Q < L*L
    assert (B-S)*w**6 < 2*q*B


def class_intervals(D):
    v = 1+D
    A = v*v-1
    assert A % D == 0 and A % 7 == 0 and A % 49
    y = 1
    lens = []
    for _ in range(5):
        v,y = grow(v),2*v*y
        assert v*v == 1+A*y*y
        j = (v.bit_length()-1)//2+1
        q = (1 << (2*j))*(v*v-1)
        assert q == A*((1<<j)*y)**2
        cnt = (q.bit_length()-1)//8+1
        for i in range(cnt):
            u = 1 << (j+i)
            assert 256**i <= q and u <= v < u*u
            assert q << (2*i) == u*u*(v*v-1) < u**6
        assert 256**cnt > q
        lens.append(cnt)
    print("Pell parameter run lengths", lens)


def rectangle(D,e,n):
    x = D+1
    assert x > e**3
    d = x*x-1
    B = x+1+2*d+2*x*d
    qs = set()
    v,t = x,1
    for k in range(2*n):
        assert v*v == 1+d*t*t and t % 2 == 1
        assert 4**k <= v <= B**(k+1)
        if k >= n:
            for l in range(n):
                j = (v.bit_length()-1)//2+1+l
                assert 2**j <= v < 4**j
                q = (v*v-1) << (2*j)
                assert q == d*(t << j)**2
                assert 4**n <= q <= B**(8*n)
                qs.add(q)
        v,t = (1+2*d)*v+2*x*d*t,2*x*v+(1+2*d)*t
    assert len(qs) == n*n
    print("rectangle n",n,"distinct denominators",len(qs),"bit range",
          min(qs).bit_length(),max(qs).bit_length())


def divisor_check():
    for Y in (100, 999, 10000, 50000):
        for W in (1, 2, 4, 12, 25, 55):
            acc = set()
            for w in range(W+1,math.isqrt(Y)+1):
                acc.update(range(w*w, Y+1, w*w))
            assert len(acc) <= Y // W
    for q in range(1, 150):
        H = 300
        u = q+H+4
        w = 1+q*q**u
        L = q*w*w*(H+1)
        assert L > H and L*L == q*(q*w**4*(H+1)**2)
        assert not L % (w*w) and math.gcd(q,w) == 1
        assert q < u**6 and q**u < w**4
    print("divisor bounds on 24 boxes and relaxed projections on 149 denominators")


if __name__ == "__main__":
    print("Python",sys.version.split()[0],"python-flint",flint.__version__)
    for d in (4,8,12,16):
        check_sieve(d)
    for j in range(2,6):
        for v in range(max(8,2**j),max(8,2**j)+15):
            relaxed_padding(v,j)
    print("60 padded words verified, each with strictly positive discrepancy")
    z,e,D = shape_data(3,1)
    N = 2592*D*D
    V = D*D*N
    v = 1+D*(1+D*N)
    assert e**3 <= V < v <= 2*V and 2**10 <= V
    print("b=3 m=1 z",z,"D bits",D.bit_length(),"V bits",V.bit_length())
    q,w,Q,roots = packet(v,10)
    assert q % 7 == 0 and q % 49 and q % D == 0
    assert sum((2*x)%64 == 0 for x in roots) >= 4
    print("j=10 i=0 forced roots",len(roots),"q bits",q.bit_length(),
          "w bits",w.bit_length(),"remaining denominator bits",Q.bit_length())
    print("This sample checks the progression before the squarefree filter.")
    class_intervals(D)
    rectangle(D,e,10)
    rectangle(D,e,20)
    divisor_check()
    print("PASS exact bounded checks")
