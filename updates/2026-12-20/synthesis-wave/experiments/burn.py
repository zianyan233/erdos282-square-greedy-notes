"""Exact finite checks for the terminal fibers and the refined four-root argument."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from random import Random
from collections import Counter


def family():
    divisors=[1]
    for r in (5,7,11,13,17,19,23):
        divisors += [d*r for d in divisors]
    R = divisors[-1]
    M = 8
    while M <= R:
        M *= 8
    W = 2*M**16*R**6
    H = 3*W
    nums=set()
    for d in divisors:
        word = [4, M*d, 3*M**4, 3*M**8, H]
        x = sum(F(1,n*n) for n in word)
        assert F(1,20) < x < F(1,12)
        assert x.denominator==W*W and lcm(W,*word[:-2])==H
        assert word[-2]%3==0 and all(gcd(n,3)==1 for n in word[:2])
        assert word[2]%9 and word[2]%3==0
        nums.add(x.numerator)
        for n in word:
            assert n==1+isqrt((x.denominator-1)//x.numerator)
            x -= F(1,n*n)
        assert x==0
    assert len(nums)==2**7
    print('Shared H,N,K,D=3 and denominator with', (W*W).bit_length(),
          'bits. Exact distinct numerators',len(nums))


def routes():
    cap = F(24057,5600)
    aa, bb = cap*F(16,81), cap*F(4,9)-1
    assert 4*aa/9-3*(7-6*aa-2*bb)/2 == 2-aa-bb
    r=Random(282)
    counts=Counter()
    for _ in range(4000):
        x=F(r.randint(4290000,4295892),10**6)
        a=16*x/81
        b=4*x/9-1
        delta0=(7-6*a-2*b)/2
        rho=(max(F(23,100),4*a/9-3*delta0)+2-a-b)/2
        assert F(23,100)<rho<8*a/27 and rho<2-a-b
        w=F(r.randint(0,155),1000)
        U=2-a-b+w
        g,e=[0],[0]
        for j in range(1,13):
            z=a*F(2,3)**j
            if j==1:
                g.append(z if r.randrange(10) else 0)
                e.append(0)
                continue
            t=rho if j==3 else 0
            y=(z-t)*F(r.randint(0,100),100)
            d=(z-t-y)*F(r.randint(0,100),100)
            typ=r.randrange(4)
            g.append(y+t*(typ==1 or typ==2))
            e.append(d+t*(typ==3))
        y,ee=sum(g),sum(e)
        L=(b+y+2*ee+w-a-1)/2
        V=3*U-2*L
        if y<U or 5*a-b-y-2*ee+w<2:
            counts['direct']+=1
            continue
        assert L+32*a/243<V and 8*a/27<V
        small=list(range(5,len(g)))
        if g[3]+e[3]>L:
            order=[3]
        elif g[2]>=V:
            order=[3,4]+small+[2]
        elif g[2]+g[3]+g[4]<V:
            order=[3,2,4]+small
        elif g[2]+g[3]<V:
            order=[3,2]+small
        elif g[2]+g[4]<V:
            order=[2,4]+small
        else:
            order=[2]+small
        X=E=0
        for j in order:
            if X+E>L:
                break
            assert X+g[j]<V+2*E
            if X+g[j]>=U:
                target=U-X
                if j==3:
                    assert X==0 and target>rho
                modulus=2*(a-w-ee+E)+3*X
                assert modulus>2*(g[j]-target)+max(1+y-g[j]-2*target,0)
                counts['partial']+=1
                break
            X+=g[j]
            E+=e[j]
        if X+E>L:
            assert a+b-w+X+max(1+y-2*(a-w-ee+E)-3*X,0)<2
            counts['whole']+=1
    assert len(counts)==3 and sum(counts.values())==4000
    print('Phase limit',cap,'and exact limiting-weight checks',dict(counts))


def groups():
    # Exhaust concrete integer profiles for the quarter-to-half selection.
    tested=0
    for k in range(1,10):
        for mask in range(1<<(k-1)):
            cuts=[0]+[j for j in range(1,k) if mask>>(j-1)&1]+[k]
            weights=[b-a for a,b in zip(cuts,cuts[1:])]
            if max(weights)*2<k:
                sub=next((w for w in weights if 4*w>=k),0)
                for w in weights:
                    if sub*4>=k:
                        break
                    sub+=w
                assert k<=4*sub<=2*k and 2*(sub+max(k-3*sub,0))<=k
            tested+=1
    print('Weight splits verified', tested)


if __name__=='__main__':
    assert __debug__
    family()
    routes()
    groups()
