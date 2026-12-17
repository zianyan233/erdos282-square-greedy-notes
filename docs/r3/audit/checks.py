"""Small exact tests for Round 3's singular and sparse arithmetic calculations."""
from fractions import Fraction as F
from math import gcd, isqrt
import sympy as sp

assert __debug__


def root(a,b):
    v = isqrt((b-1)//a)+1
    assert a*(v-1)**2 < b <= a*v*v
    return v


def departure():
    bits=[]
    for b in range(4,12):
        u=2**b
        T=9*u//4
        q=T*T-1
        assert q%8==7 and gcd((q+81)//16,q)==1
        z,S=T,1
        for _ in range(b-1):
            z,S=2*z*z-1,2*S*z
        n=2*z*z-1
        assert z*z-1==q*S*S
        assert n%16==1
        assert root(1,n*n-1)==n
        assert root(1,n*n*(n*n-1))==n*n
        m=n**3-(n-1)//2
        assert m==root(1,n**4*(n*n-1))
        assert m*m-n**4*(n*n-1)==n**3+(n-1)**2//4
        A=(4*n*n-3*n+1)//2
        B=2*n**4*(n-1)*m*m
        assert gcd(A,B)==1
        assert A*(n**4*(n*n-1)*m*m)==B*(m*m-n**4*(n*n-1))
        w=root(A,B)
        assert A*w*w>B
        assert 22*z**9 < w < 23*z**9
        Q=F(A*w*w,B)
        D=Q.numerator-Q.denominator
        assert F(D,Q.denominator*w*w)==F(A,B)-F(1,w*w)
        assert D*w<4*Q.denominator
        bits.append(w.bit_length())
    print("Chebyshev, exact post-departure defects and fresh-step identities for b=4..11. Bits of w:",bits)


def sparse():
    count=0
    for ell in sp.primerange(2000,100000):
        if ell%4!=3:
            continue
        for j in range(4):
            p=(ell+15)//16+j
            d=16*p-ell
            assert root(p,ell)==4
            n=root(d,16*ell)
            z=d*n*n-16*ell
            assert 0<z<2*d*n
            m=root(z,16*n*n*ell)
            if m>=ell:
                continue
            h=root(z*m*m-16*n*n*ell,16*n*n*ell*m*m)
            r=F(p,ell)-F(1,16)-F(1,n*n)-F(1,m*m)
            assert root(r.numerator,r.denominator)==h
            count+=1
    for D in range(1,501):
        for a in [F(1,8),F(1,10000),F(249,1000)]:
            sigma=a/2
            c=sigma/(2*D)
            eta=c/10
            assert max(sigma+c/4,sigma+F(1,2)-c,F(1,2)+5*eta/2+c/2,1+5*eta/2-3*c/4)<1
    print("Sparse integer ceilings and fourth-root formula:",count,"cases. Gap exponents verified in 1500 parameter examples.")


def algebra():
    X,v,A,B,C,Y=sp.symbols('X v A B C Y')
    G=A*X**2+B*X+C
    P=(X-v)*G
    assert sp.expand(sp.discriminant(P,X)-G.subs(X,v)**2*sp.discriminant(G,X))==0
    assert sp.expand(-4*A**3-27*(-v**3-A*v)**2-(-3*v**2-4*A)*(3*v**2+A)**2)==0
    for t in range(1,51):
        U=9*F(3,2)**t
        assert (U*2**(t-1)).denominator==2 and 4*U-2>0
    print("General cubic derivative discriminant and depressed cubic identities verified. Parity tested for t=1..50.")


if __name__=='__main__':
    departure()
    sparse()
    algebra()
