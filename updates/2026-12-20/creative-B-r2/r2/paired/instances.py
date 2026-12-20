"""Exact integer examples and polynomial resultant certificates for the paired seeds."""
from math import gcd, isqrt, lcm
import sympy as sp

def data(t):
    s = (t*t+1)//2
    rho = t*(1+s)
    U = 5*s**3+27*s*s+3
    for R, V in ((0,5*s**5+86*s*s-3*rho),(1,5*s**5+86*s*s+4)):
        assert U%5==V%5==0
        u,v = U//5,V//5
        a,rem = divmod(u*u+v*v-R,s*s)
        assert rem==0
        yield R,s,u,v,a

def progression():
    t=sp.Symbol("t")
    s=(t*t+1)/2
    U=5*s**3+27*s*s+3
    L=1000
    for R,V in ((0,5*s**5+86*s*s-3*t*(s+1)), (1,5*s**5+86*s*s+4)):
        A=sp.cancel((U*U+V*V-25*R)/s**2)
        # Multiply by powers of 2 to have integer polynomials, then compute resultants.
        def clear(f):
            den,p=sp.Poly(f,t,domain=sp.QQ).clear_denoms(convert=True)
            assert int(den)&(int(den)-1)==0
            return p
        for f,g in ((U,V),(A,U*V),(s,U*V)):
            a,b=map(clear,(f,g))
            d=abs(int(a.resultant(b)))
            assert d
            L=lcm(L,d)
            print('R',R,'degrees',a.degree(),b.degree(),'absolute resultant',d)
    print('A valid step of the progression t = 1 + L*j is L =',L)
    return L

def check(t,verbose=False):
    assert t>=11 and (t-1)%10==0
    for R,s,u,v,A in data(t):
        M=u*v
        n=s*u
        k=s*v
        assert gcd(u,v)==gcd(s,M)==gcd(A,M)==1
        assert M<=n*n and n>2**42
        assert n==1+isqrt(M*M//A)
        assert A*(n-1)**2<M*M<A*n*n
        B=A*n*n-M*M
        assert B==u*u*(u*u-R)
        assert k==isqrt((M*n)**2//B)
        assert (B*k*k==(M*n)**2)==(R==0)
        g,h=gcd(n,k),gcd(n,M)
        assert (g,h,gcd(k,M))==(s,u,v)
        assert n<4*g**4 and (M*n)%k==0 and (h*g)%n==0
        assert (u*u+v*v)%s**2==R
        assert (n*k)**2//gcd((n*k)**2,M**2*(n*n+k*k))==(1 if R==0 else s*s)
        assert M*M>9*A
        if verbose: print('t',t,'R',R,'s',s,'A',A,'M',M,'n',n,'k',k,'h',h,'D',1 if R==0 else s*s)

if __name__=='__main__':
    assert __debug__
    L=progression()
    for j in range(1,11): check(1+L*j)
    print('Ten pairs on the progression verified.')
    for t in range(101,10001,10):
        if all(gcd(u,v)==gcd(s,u*v)==gcd(A,u*v)==1 for R,s,u,v,A in data(t)):
            check(t,True)
            break
