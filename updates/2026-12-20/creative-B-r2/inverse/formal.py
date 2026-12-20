#!/usr/bin/env python3
"""Formal extraction of reciprocal squares from rational functions at infinity.

A finite formal expansion is not a proof of convergence, integrality at a seed,
or infinite greedy behaviour. Computations use fractions throughout.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt, ceil


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def prod(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y:
                    r[i+j]+=x*y
    return trim(r)


def coeff(a,i):
    return a[i] if 0 <= i < len(a) else 0


def rootq(x):
    if x <= 0:
        return
    s=Q(isqrt(x.numerator),isqrt(x.denominator))
    if s*s==x:
        return s


def exact_divide(a,b):
    a,b=trim(list(a)),trim(list(b))
    if len(b)>len(a):
        return None
    quotient=[Q(0)]*(len(a)-len(b)+1)
    for j in range(len(quotient)-1,-1,-1):
        v=Q(a[j+len(b)-1],b[-1])
        quotient[j]=v
        if v:
            for i,x in enumerate(b):
                a[i+j]-=v*x
    return None if any(a) else trim(quotient)


def pell(m,inc,a,d,p,h,s,rounded):
    # Detect a polynomial D=t^(m-inc)*H(z)/s with
    # D^2=N^2-1/R and N/D a polynomial, where z=t^-2.
    if inc>m or len(trim(a[:]))>len(d)-inc:
        return
    square=exact_divide(d[inc:],a)
    if not square or len(square)%2==0:
        return
    H=[h]
    for k in range(1,(len(square)+1)//2):
        H.append((square[k]-sum(H[i]*H[k-i] for i in range(1,k)))/(2*h))
    if prod(H,H)!=square or 2*(len(H)-1)>m-inc:
        return
    quotient=exact_divide(p,H)
    if not quotient or 2*(len(quotient)-1)>inc:
        return
    # With rounding, only absorb a Pell suffix if D(0)=0, so every
    # future polynomial in that suffix has zero constant coefficient.
    if rounded and 2*(len(H)-1)==m-inc:
        return
    return (m-inc,tuple(x/s for x in H))


def extract(m,a,b,limit=7,rounded=False):
    # R=s^2 z^m A(z)/B(z), z=1/t^2, A(0)=B(0)=1.
    s=Q(1)
    roots=[]
    for _ in range(limit):
        p=[Q(1)]
        pp=[Q(1)]
        for k in range(1,m//2+1):
            known=sum(p[j]*p[k-j] for j in range(1,k))
            target=coeff(b,k)-sum(a[j]*pp[k-j] for j in range(1,min(k+1,len(a))))
            p.append(Q(target-known,2))
            pp.append(target)
        if rounded and m%2==0:
            p[-1]=s*ceil(p[-1]/s)
        while True:
            pp=prod(p,p)
            ap=prod(a,pp)
            d=trim([coeff(ap,k)-coeff(b,k) for k in range(max(len(ap),len(b)))])
            if not d:
                roots.append((m,tuple(x/s for x in p)))
                return roots,"finite",None
            inc=next(i for i,x in enumerate(d) if x)
            if rounded and m%2==0 and d[inc]<0:
                # An exact integer constant with the next term positive
                # in 1/sqrt(R) requires the larger integer constant.
                assert 2*inc>m
                p[-1]+=s
                continue
            break
        roots.append((m,tuple(x/s for x in p)))
        assert 2*inc>=m if rounded else 2*inc>m
        leading=d[inc]
        h=rootq(leading)
        if not h:
            return roots,("negative" if leading<0 else "nonsquare"),leading
        if 2*inc>m:
            certificate=pell(m,inc,a,d,p,h,s,rounded)
            if certificate:
                return roots, "Pell", certificate
        m,a,b,s=m+inc,[Q(x,leading) for x in d[inc:]],prod(b,pp),s*h
    return roots,"cap",None


def describe(result):
    roots,why,lead=result
    return f"degrees={[m for m,p in roots]}  reason={why}"


def search(start,degree,horizon,rounded=False):
    stats=Counter()
    best=[]
    for candidate in product(range(-horizon,horizon+1),repeat=2*degree):
        a=[1,*candidate[:degree]]
        b=[1,*candidate[degree:]]
        result=extract(start,a,b,rounded=rounded)
        roots,why,_=result
        stats[len(roots),why]+=1
        if len(roots)>=4 and why!="Pell":
            best.append((candidate,result))
    print(f"rounded={rounded}  R=z^{start} A(z)/B(z),  z=t^(-2), A(0)=B(0)=1, degree <= {degree}, coefficients in [-{horizon},{horizon}]")
    print("total",sum(stats.values()))
    for key,n in sorted(stats.items()):
        print("formal roots",key[0],"exit",key[1],"cases",n)
    best.sort(key=lambda k:-len(k[1][0]))
    for candidate,result in best[:1]:
        print("coefficients",candidate,describe(result)[:250])
    print(flush=True)
    return stats


if __name__=="__main__":
    for rounded in (False,True):
        stats=search(1,2,8,rounded)
        stats+=search(1,3,3,rounded)
        for m in range(2,8):
            stats+=search(m,2,5,rounded)
        tally=Counter()
        for (k,why),n in stats.items():
            tally[why]+=n
        print("summary",rounded,"total",sum(tally.values()),dict(tally))
        assert tally["cap"]==0
