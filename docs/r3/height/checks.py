"""Exact finite and algebraic checks. No Vojta inequalities are assumed or verified here."""
from math import gcd, isqrt, prod
from fractions import Fraction as F
import sympy as s

def primes(n):
    return tuple(int(p) for p in s.factorint(n))

def test_pairs():
    total, fresh, long = 0, 0, 0
    for x in range(4, 260):
        for N in range(isqrt(x**3 // 4), isqrt(x**3 // 4)+250):
            if N<=x:
                continue
            r=F(1,x*x)+F(1,N*N)
            if r>=F(1,(x-1)**2):
                continue
            g=gcd(x,N)
            d,l=x//g,N//g
            c=x*(1-1/(r*x*x))
            A=(r*x*x).numerator
            D=(r*x*x-1).numerator
            R=prod(p for p in primes(x) if r.denominator%p and r.numerator%p)
            assert 0<c<2 and (A,D)==(d*d+l*l,d*d)
            assert A%(R*R)==0 and A*c==x*D
            loss=(x//R)*D*2/c
            assert F(N*N)==x**3/c*(1-c/x)
            assert x <= (x//R)**2*D/c and N <= loss**3
            total+=1
            fresh+=(R>1)
            long+=(N*N>=x**3)
    assert fresh and long
    print("Greedy final pairs:", total, "with a fresh prime:", fresh, "with N^2 >= x^3:",long)
    for ratio, start, factor in [(0,8,18),(F(1,10),10,18),(0,9,28),(F(1,10),13,28)]:
        slope = 6 if factor==18 else 8
        f=lambda k: slope*ratio+factor*F(2,3)**k
        assert f(start)<1<=f(start-1)
        print("Slope, root coefficient, bound on log q / W, first k, margin:",slope,factor,ratio,start,1-f(start))

def test_wedges():
    x,y,r=s.symbols("x y r")
    vars=(r,x,y)
    incoming=(r,r-1/x**2)
    Q=[a*b**2 for a,b in zip(incoming,(x,y))]
    c=[b*(1-1/a) for a,b in zip(Q,(x,y))]
    grad=lambda f:[f.diff(z)/f for z in vars]
    for mask in range(4):
        a,b=[Q[i]-1 if mask>>i&1 else v for i,v in enumerate((x,y))]
        J=s.Matrix([grad(r),grad(a),grad(b)]).det()
        mul=prod(2*v/(v-1) for i,v in enumerate(Q) if mask>>i&1)
        assert s.cancel(J-mul/(r*x*y))==0
    J=s.Matrix([grad(r)]+[grad(v) for v in c]).det()
    assert s.cancel(J-prod((1+1/v)/u for v,u in zip(Q,c))/r)==0
    print("Two-variable logarithmic wedge identity, four finite choices and real Jacobian verified.")
    L=s.Matrix([[(x**j).diff(x,i) for j in (2,3,5)] for i in range(3)])
    A=s.Matrix([[r,1,2],[4,1,0],[2,r,r**2]])
    assert s.cancel((L*A).det()-L.det()*A.det())==0 and L.det()==6*x**7
    print("Wronskian basis change checked on three monomials.")
if __name__=="__main__":
    test_pairs()
    test_wedges()
