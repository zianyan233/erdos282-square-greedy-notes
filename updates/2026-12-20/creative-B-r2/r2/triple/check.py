"""Exact finite checks for the three-root reset identities."""
from math import gcd, isqrt
from fractions import Fraction as R
from flint import nmod_poly

def check(k,u):
    S=2*k+1
    M=k*(k+1)
    a=isqrt(M*M//S)+1
    D=S*a*a-M*M
    zeta=isqrt(D)
    assert zeta*zeta==D and a*M%zeta==0
    N=a*M//zeta
    g=gcd(a,N)
    assert a==g*u
    v=N//g
    assert M%(u*v)==0
    t=M//(u*v)
    assert g%t==0
    z=g//t
    assert S*z*z==u*u+v*v and gcd(u,v*z)==gcd(v,z)==1
    assert (z*z-S*u*u)%v==0
    p=(z*z-S*u*u)//v
    V=2*t*u
    U=S-p*V
    W=p*p+4*u*u
    assert U*U-W*V*V==1
    assert z*z==(p*p+u*u)*U+p*(p*p+3*u*u)*V
    T=p*z*z+2*u*u*v
    assert T==p*(p*p+3*u*u)*U+(p*p+u*u)*W*V
    assert T*T+4*u**6==W*z**4
    assert gcd(T,u)==1
    assert S*(a-1)**2<M*M<S*a*a
    assert R(1,k*k)==R(1,(k+1)**2)+R(1,a*a)+R(1,N*N)
    print(k,a,N,u,v,t,z,p,T)

def sample_laurent():
    for i in range(4,45):
        x=R(i,2)-R(1,2*i)
        z=R(i,2)+R(1,2*i)
        v=x**3+2*x
        t=x*(x*x+1)*(x*x+3)/4
        k=x*x*(x*x+3)/2
        a=t*z
        N=a*v
        assert k*(k+1)==t*v and (2*k+1)*z*z==v*v+1
        assert 1/k**2==1/(k+1)**2+1/a**2+1/N**2<1/(k+1)**2+1/(a-1)**2
        assert k.denominator>1
    print('Laurent identities and failure of integrality, 41 samples')

def char_three():
    X=nmod_poly([0,1],3)
    k=2*X**6+X**4
    a=(X**3+X)**3
    N=X**16+X**12+2*X**10+X**6+X**4
    assert (2*k+1)*a*a*N*N==k*k*(k+1)**2*(a*a+N*N)
    assert 2*a.degree()==3*k.degree() and 4*N.degree()>=9*k.degree()
    assert a.derivative()==0 and k.derivative()!=0
    print('Characteristic 3 counterexample, degrees', k.degree(),a.degree(),N.degree())

if __name__=='__main__':
    assert __debug__
    print('k a N u v t z p T')
    for k,u in [(8,1),(14,1),(18,1),(36,4),(168,7),(53618,2)]:
        check(k,u)
    assert all(v*(v*v+2)>=8*(1+v*v) for v in range(8,100))
    for v in (70,408):
        assert (1+v*v)%169==0
        k=((1+v*v)//169-1)//2
        assert (k*(k+1)%v==0)==(v==70)
    sample_laurent()
    char_three()
