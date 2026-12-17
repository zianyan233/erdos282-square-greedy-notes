"""Exact Pell-divisor tests and finite searches for the suffix inequalities."""
from fractions import Fraction as F
from math import prod, gcd, isqrt
from scan import scan
import sympy as sy
SMALL=prod(sy.primerange(5,2000))

def pell(e):
    """Return A,g for A+g sqrt(2)=(1+sqrt(2))^e."""
    if e==0:
        return 1,0
    x,y=pell(e//2)
    x,y=x*x+2*y*y,2*x*y
    if e%2:
        x,y=x+2*y,x+y
    assert x*x-2*y*y == (-1)**e
    return x,y

def word(roots):
    r=F(0)
    for n in reversed(roots):
        r+=F(1,n*n)
        assert F(1,n*n)<=r<F(1,(n-1)**2)
    assert all(4*y*y>=x**3 and x<y for x,y in zip(roots,roots[1:]))
    return r

def inert_prime(B):
    """Prove p>=B prime via 3-power divisibility of all local orders."""
    m=3
    while m*m < 100*B:
        m*=3
    t=(B+2*m-1)//(2*m)
    t+=1-t%2
    while True:
        p=2*m*t+1
        if gcd(p,SMALL)>1:
            t+=2
            continue
        assert p<m*m
        if pow(2,p-1,p)==1 and gcd(p,pow(2,(p-1)//3,p)-1)==1:
            # For each prime r|p, ord_r(2)|p-1 but not (p-1)/3.
            # Thus m|r-1 and every r>sqrt(p).
            assert p%4==3 and p>=B
            return p
        t+=2

def elementary_toys():
    for x in range(4,101):
        r=word([x,x*x+1,x*(x*x+1)])
        assert r==F(x*x+2,x*x*(x*x+1))
        assert r.denominator<=2*x**4
    for e in range(3,101,2):
        A,g=pell(e)
        assert word([g,g*A])==F(2,A*A)
        assert A*A<=2*g**4
    for e in range(7,100,6):
        a,_=pell(e); A,g=pell(3*e)
        assert A==a*(4*a*a+3) and (4*a*a+3)%7==0
        x=(4*a*a+3)//7
        r=word([x,g,g*A])
        assert r==F(49*a*a+2,A*A)
        assert r.denominator<=2*x**4
    print('Small Pell and polynomial families passed.')

def phi_test():
    t=sy.Symbol('t')
    U={1:t,3:4*t**3+3*t}
    for d in range(5,106,2):
        U[d]=sy.Poly((4*t*t+2)*U[d-2]-U[d-4],t).as_expr()
    for d in range(1,106,2):
        P=sy.Poly(U[d],t,domain=sy.ZZ)
        assert P.content()==1
        for e in sy.divisors(d)[:-1]:
            P=P.exquo(phi[e])
        assert P.degree()==sy.totient(d)
        phi[d]=P
    print('Primitive polynomial factors checked over ZZ for all odd d<=105.')

def test_cyclotomic():
    M=105
    choices={0:()}
    for j in sy.divisors(M):
        h=int(sy.totient(j))
        choices.update({e+h:L+(j,) for e,L in choices.items()})
    assert len(choices)==M+1
    # Uniform lower powers of the auxiliary prime for k>=3.
    C={3:F(6),4:F(2),5:F(7,5),6:F(6,5),7:F(11,10)}
    for k in range(2,8):
        ds=[M]
        for _ in range(k-1):
            ds+=[(2*ds[-1]-1)//3]
        ds=ds[:0:-1]
        assert all(3*(10*d+1)<20*n for d,n in zip(ds,ds[1:]+[M]))
        cap=F(2*M)+F(k-1,5)-4*ds[0]
        if k>2:
            assert cap*C[k]<2*M
        else:
            assert cap<0
        for e in [3,5]:
            X,_=pell(e)
            A,g=pell(M*e)
            factors={d:int(phi[d].eval(X)) for d in sy.divisors(M)}
            assert prod(factors.values())==A
            divisors=[prod(factors[d] for d in choices[n]) for n in ds]
            assert all(A%v==0 for v in divisors)
            r=word(divisors+[g,g*A])
            assert r.denominator<=A*A
            if k==2:
                assert r.denominator<=2*divisors[0]**4
                ell=2
            else:
                Y=(A*A+divisors[0]**4-1)//divisors[0]**4
                ell=inert_prime(Y)
                assert r.denominator<=ell*divisors[0]**4
                assert (g*A)**C[k].denominator>=ell**C[k].numerator
        print('k',k,'degrees',ds+[M,2*M],'tested C',C.get(k,'q=2'),'last q bits',ell.bit_length())
    for k in (9,13):
        qratio=F(0) if k==9 else F(1,10)
        gap=1-8*qratio-28*F(2,3)**k
        assert gap>0
        print('Second rank-drop threshold k',k,'margin',gap)
    print('All Pell-divisor, prime-certificate and exponent tests passed.')

if __name__=='__main__':
    phi={}
    elementary_toys()
    phi_test()
    test_cyclotomic()
    scan()
