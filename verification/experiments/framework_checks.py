"""Deterministic checks. Infinite statements in the notes are paper proofs."""
from fractions import Fraction as F
from math import comb, gcd, isqrt, prod, lcm
from itertools import product
from collections import Counter
from sympy import symbols, Poly, QQ, primerange

def near_threshold():
    # Eisenstein for P(T+1), followed by exact rational bracketing.
    for d in (5,9,17,33,65,129):
        a=F(3,2)
        minimum=a**(d-1)/2-a
        h=1+4*((minimum-1)//4+1)
        assert 0<h-minimum<=4 and h%4==1
        assert all((comb(d,k)-comb(d-1,k)-(k==1)-(k==0)*(1+h))%2==0
                   for k in range(d))
        assert (-1-h)%4==2
        def p(t):
            return t**d-t**(d-1)-t-h
        lo,hi=a,F(2)
        assert p(lo)<0<p(hi)
        for _ in range(40):
            mid=(lo+hi)/2
            if p(mid)>0: hi=mid
            else:lo=mid
        assert p(lo)<0<p(hi)
        print(f"d={d:3}, h={h}, 3/2 < lambda < 3/2 + {hi-a}")

def poly_gap():
    X=symbols("X")
    cases=products=exceptional=0
    for gaps in product((F(1),F(2),F(4),F(3,2)),repeat=4):
        U=Poly(X,X,domain=QQ)
        steps=[]
        for j,(s,t) in enumerate(zip(gaps,gaps[1:])):
            U=U*U*F(1,s)-U+t
            assert U.degree()==2**(j+1)
            assert all(V.gcd(U).degree()==0 for V in steps)
            steps.append(U)
        for mask in range(1,8):
            I=[j for j in range(3) if mask>>j & 1]
            P=prod(steps[j] for j in I)
            lc=F(P.LC())/prod(gaps[j] for j in I)
            assert isqrt(lc.numerator)**2==lc.numerator and isqrt(lc.denominator)**2==lc.denominator
            exc=all(gaps[j]==4*gaps[j+1] for j in I)
            # Square over C iff all multiplicities in square-free factorization even.
            assert exc == all(m%2==0 for _,m in P.sqf_list()[1])
            exceptional+=exc
            products+=1
        cases+=1
    print(f"R1 formal iteration: {cases} rational gap lists, {products} subproducts, {exceptional} polynomial squares")
    s,t,u,w,v,b=symbols("s t u w v b")
    h=t-s/4
    A=s*(2*h-t)
    B=s*s*(h*h-t*h+t*u)
    Z=w*w/s+h
    assert (w**6+A*w**4+B*w**2-(s*v*w)**2*t*b-s**2*w**2*(Z**2-t*Z+t*u-t*b*v*v)).cancel()==0
    assert (A**2-4*B-s**2*(t**2-4*t*u)).expand()==0
    print("R2 symbolic cubic and discriminant factor checked")

def prefix():
    nset=list(primerange(2,401))
    tot=0
    for k in range(10,401):
        for mask in range(8):
            roots=[s for s in (2,3,4) if mask>>(s-2) & 1]+list(range(5,k+1))
            # Adjoin a root that can catch some high primes of the prefix.
            h=(k+1)**2*nset[sum(2*p<=k for p in nset)]
            L=lcm(*roots,h)
            p=sum((L//r)**2 for r in roots)+(L//h)**2
            q=L**2//gcd(L**2,p)
            test=prod(l for l in nset if k<2*l<=2*k and h%l)
            assert q%(test**2)==0
            tot+=1
    print("prefix prime charging:",tot,"finite root sets")

def half():
    # Minimal a/M² by the cancellation lemma, with an independent Fraction cross-check.
    a,M,last=2,2,0
    rem=F(1,2)
    for i in range(26):
        n=max(last+1,isqrt((M*M-1)//a)+1)
        g=gcd(n,M)
        t=a*(n//g)**2-(M//g)**2
        assert t>0
        d=max(v for v in range(1,g+1) if g%v==0 and t%(v*v)==0)
        b,N=t//(d*d),M*(n//g)//d
        rem-=F(1,n*n)
        assert F(b,N**2)==rem and gcd(d,(n//g)*(M//g))==1
        gap_large=(t*g*g)**2>=n*a*a
        overlap_small=g**8<=n
        if i>=7: assert b>=a>1
        if i>=11: assert gap_large and overlap_small
        if i==10: assert g==540 and not overlap_small
        print(f"1/2 i={i:2} bits(n)={n.bit_length():5} bits(a)={a.bit_length():5} g={g:5} d={d} numerator_nondecreasing={b>=a} s^2>=n={gap_large} g^8<=n={overlap_small}")
        a,M,last=b,N,n

def inputs():
    # Baseline census and fixed input comparisons. Use the unused-root rule.
    for p,q in ((1,2),(1,3),(1,5),(1,10),(1,15),(1,20),(2,5),(3,2)):
        v=F(p,q)
        L=1
        digits=[]
        ordinary=False
        for k in range(23):
            n=max((digits[-1]+1 if digits else 1),1+isqrt((v.denominator-1)//v.numerator))
            ordinary |= n>=5 and (not digits or n>digits[-1]+1)
            if ordinary:
                assert v<F(1,(n-1)**2)
            assert q*L**2 % v.denominator==0
            digits.append(n)
            L=lcm(L,n)
            v-=F(1,n*n)
            assert v>=0
            if not v:break
        if (p,q)==(1,2):
            assert digits[:8]==[2,3,4,5,6,11,54,519]
        print(f"{p}/{q}: tested={len(digits)} zero={v==0} first={digits[:8]} last_root_bits={digits[-1].bit_length()} next_num_bits={v.numerator.bit_length()}")
    # Prefix histogram. Stop on first crossing, with a cap that is checked.
    for Q in (100,300,600):
        counts=Counter()
        for q in range(2,Q+1):
            for p in range(1,5*q//8+1):
                if gcd(p,q)>1:continue
                a,b,z=p,q,0
                for i in range(100):
                    n=max(z+1,1+isqrt((b-1)//a))
                    if n*n>=Q:
                        counts[i]+=1
                        break
                    a,b=a*n*n-b,b*n*n
                    if not a:
                        counts[-1]+=1
                        break
                    g=gcd(a,b)
                    a,b,z=a//g,b//g,n
                else: raise AssertionError
        print(f"p/q in (0,5/8], Q={Q}, first index n>=sqrt(Q), -1 means stopped earlier:",dict(sorted(counts.items())))

if __name__=="__main__":
    near_threshold()
    poly_gap()
    prefix()
    inputs()
    half()
