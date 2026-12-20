"""Strict rational intervals for the two upper endpoints. Requires python-flint."""
from flint import fmpq as Q, fmpz as Z
from functools import lru_cache
import hashlib


def tail(k, m):
    """Enclose T_k = sum_{n>k} 1/n^2 by strict rational inequalities."""
    assert k > 0 and m > 0
    # beta(j+1,k+1) = j! / ((k+1)...(k+j+1)).
    k = Z(k)
    b, lo = Q(1, k+1), Q(0)
    for j in range(m):
        lo += b / (j+1)
        b *= Q(j+1, k+j+2)
    return lo, lo + b * Q(k+m+1, (m+1)*k)


def sum_interval(a,b):
    if b-a <= 32:
        return sum((Q(1,i*i) for i in range(a,b)), Q(0))
    h=(a+b)//2
    return sum_interval(a,h) + sum_interval(h,b)


@lru_cache(None)
def alpha(places):
    # m = K. beta(K+1,K) < 1 / 4^(K-1) follows by x(1-x)<=1/4.
    k=2*places+20
    s=sum_interval(2,k+1)
    l,h=tail(k,k)
    assert (h-l)*Z(10)**places < 1
    return s+l,s+h


def digest(n):
    return hashlib.sha256(str(n).encode('ascii')).hexdigest()[:20]


def root(r):
    assert r > 0
    return ((r.q-1)//r.p).isqrt()+1


def certify(d, m, j, x=None, label='decimal'):
    l,h=alpha((d+4)*(m+1))
    den=Z(10)**d
    if x is None:
        a=(l*den).floor()
        assert a==(h*den).floor()
        x=Q(a,den)
    assert 0 < x < l
    # S_K <= x < S_{K+1} iff T_K >= alpha-x > T_{K+1}.
    # 1/(k+1)<T_k<1/k locates k to one of two adjacent integers.
    q=(1/(l-x)).floor()
    assert q==(1/(h-x)).floor()
    for k in (q,q-1):
        u,v=tail(k,m)
        lo=x-h+u
        hi=x-l+v
        if 0<lo<hi<Q(1,(k+1)**2):
            break
    else:
        raise ArithmeticError('cannot certify cut')
    assert k>5
    print(f'{label} d={d}, reduced denominator {x.q}, x numerator sha256 prefix {digest(x.p)}')
    print(f'  Consecutive roots 2..{k} inclusive, then {j} strict greedy steps')
    post=[]
    last=k+1
    for _ in range(j):
        n=root(lo)
        assert n==root(hi) and last<n and Q(1,n*n)<lo<hi<Q(1,(n-1)**2)
        post.append(str(n) if n.bit_length()<80 else f'{n.bit_length()}b/{digest(n)}')
        lo-=Q(1,n*n)
        hi-=Q(1,n*n)
        last=n
    assert lo>0
    print('  Post-skip roots (large ones as bits/sha256 prefix)',', '.join(post))
    print(f'  Positive after {k-1+j} subtractions at x, {k+j} at 1+x')
    return k


def near_units():
    for k,d in ((1,1024),(2,1536),(97,2048)):
        rem=Q(1,2**d-1)
        x=Q(1,k*k)+rem
        l,_=alpha(16)
        assert (x-1 if k==1 else x)<l and root(x)==k
        assert x-Q(1,k*k)==rem
        n=Z(k)
        sizes=[]
        for j in range(7):
            n0=n
            n=root(rem)
            assert n0<n and Q(1,n*n)<rem<Q(1,(n-1)**2)
            rem-=Q(1,n*n)
            sizes.append(n.bit_length())
        print(f'1/{k}^2 + 1/(2^{d}-1), first seven subsequent root bit lengths {sizes}')
        assert rem>0


if __name__=='__main__':
    assert __debug__
    for k in (1,2,10,100,1000):
        l,h=tail(k,11)
        a,b=alpha(60)
        s=sum_interval(2,k+1)
        assert s+l<a<b<s+h
    A0,A1,B0,B1=Q(1),Q(3),Q(0),Q(5)
    for i in range(1,7):
        c=11*i*i+11*i+3
        A0,A1=A1,(c*A1+i*i*A0)/(i+1)**2
        B0,B1=B1,(c*B1+i*i*B0)/(i+1)**2
        if i in (1,3,5):
            certify(2*(i+1),48,6,x=B1/A1-1,label=f'Apery n={i+1}')
    for d in (5,20,60,128):
        certify(d,48,6)
    near_units()
