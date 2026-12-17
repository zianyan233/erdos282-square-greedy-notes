"""Exact rational arithmetic and finite cover checks for audit/findings.md."""

from fractions import Fraction as F
from itertools import combinations
from math import comb

def prime_exponents():
    x = F(45,19)
    assert F(5,3)*x-3 < 1
    assert F(19,9)*x-4 == 1
    assert F(19,9)*F(7,3)-4 == F(25,27)
    assert x-F(9,4)==F(9,76)
    assert 4**19 < 64**7
    assert 4**5 < 64**8
    assert (F(5,2)*F(8,27)) < 1 and F(5,2)*F(2,3) < 2
    print("S", "two-term exponent at 45/19", F(5,3)*x-3, "three-term", F(19,9)*x-4)
    print("S", "inert prime, x=7/3", F(19,9)*F(7,3)-4)

def global_exponents():
    x=F(37,20)
    L = 3*x*F(2,3)**9
    sigma = F(1,10000)
    v = x+sigma+F(1,6)-(F(1,2)-L)/21
    # Worst slope below d=1, above d=1, in slack, respectively.
    assert F(1,6)-F(1,42)>0
    assert -F(1,6)-F(1,42)<0
    assert -F(1,2)+F(3,42)<0
    assert v == F(2755388281,1377810000)
    assert v < 2-sigma
    print("G", "L", L, "worst exponent", v, "margin below 2-sigma", 2-sigma-v)
    # Independent decomposition into seven disjoint perfect matchings.
    pairsets=[{tuple(sorted((j,(2*i-j)%7))) for j in range(7) if j!=i} | {(i,7)} for i in range(7)]
    assert all(len(s)==4 and len({v for edge in s for v in edge})==8 for s in pairsets)
    assert sum(len(s) for s in pairsets) == len(set.union(*pairsets)) == comb(8,2)

def cover():
    # Validation of the four-bin version of S2. Represent indices >=9 by one
    # vertex when checking capacities. Its full capacity is the geometric tail.
    a=F(2,3)
    x=F(159,65)
    J={3,7}
    top=[{4},{5,8},{6,9}]
    bins=[(J,F(1))]+[(i|j,F(1,2)) for i,j in combinations(top,2)]
    assert sum(w for _,w in bins)==F(5,2)
    V=list(range(3,10))
    assert all(sum(w for I,w in bins if j in I)==1 for j in V)
    cap=max(sum((a**j if j<9 else 3*a**j) for j in I) for I,w in bins)
    assert cap==a**4+a**5+a**8
    assert cap*x+4*x/9-1 < F(99,100)
    for k in range(1,4):
        for w in combinations(V,k):
            score=sum(q*((len(set(w)&I)>0)+2*(set(w)<=I)) for I,q in bins)
            assert score>=4-k
    assert F(53,2)-F(65,6)*x==0
    print("S2 four-bin cover", "threshold", x, "largest u2+V_I",cap*x+4*x/9-1)

if __name__=="__main__":
    prime_exponents()
    global_exponents()
    cover()

def ordering():
    from itertools import combinations_with_replacement
    from sympy import sqrt, simplify, N
    for s,den,alpha in [(1,4,(5-sqrt(17))/4),(2,3,(4-sqrt(10))/3)]:
        assert 0 < alpha < F(1,3)
        assert simplify(s*(1-alpha)*(1-den*alpha)-(s+1)*alpha**2)==0
        for k in range(1,1001):
            assert sum(min(s*i,k-i) for i in range(k+1))==k*k//den
            assert den*(k*k//den)>=k*k-1
        ncases=0
        for w in range(1,10):
            for size in range(6):
                for leaves in combinations_with_replacement(range(1,w+1),size):
                    L=sum(leaves)
                    for h in (0,w):
                        opt=max(min(s*(h+sum(leaves[:i])),L+w-h-sum(leaves[:i]))
                                for i in range(size+1))
                        assert opt*(s+1)>=s*L
                        ncases+=1
        print("s",s,"equal-weight identities through 1000, center cases",ncases,
              "alpha",alpha,"threshold",N((11+alpha)/6))

if __name__=="__main__":
    ordering()
