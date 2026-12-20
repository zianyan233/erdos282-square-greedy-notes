"""Finite calculations for THREE_STATES.md. Rank and descent use the paper proof."""
from fractions import Fraction as Q
from itertools import product
from flint import fmpq


def residue_test(d, p):
    # u, u+9w², u+25w² equal d_j times squares, gcd(u,w)=1.
    sq={z*z%p for z in range(p)}
    allowed=[{s*z%p for z in sq} for s in d]
    return any((u or w) and all((u+c*w*w)%p in allowed[j] for j,c in enumerate((0,9,25)))
               for u,w in product(range(p), repeat=2))


def audit():
    x=Q(19,36)
    s=[Q(1,4),Q(13,36),Q(61,144)]
    assert tuple(x-p for p in s)==(Q(5,18),Q(1,6),Q(5,48))
    assert (x-s[0])*(x-s[1])*(x-s[2])==Q(5,72)**2
    assert [144*(x-v) for v in reversed(s)]==[15,24,40]
    assert x<sum(Q(1,j*j) for j in range(2,10))
    # At 3 or 5 the field test already gives the implications used in the descent.
    survivors=[]
    for t,a,b,c in product((-1,1),(0,1),(0,1),(0,1)):
        d=(t*3**a*5**b, t*3**a*2**c, 5**b*2**c)
        ok3,ok5=(residue_test(d,p) for p in (3,5))
        assert not ok3 or b==c
        assert not ok5 or a==c
        if ok3 and ok5:
            survivors.append(d)
    assert len(survivors)==4
    print("Descent classes passing mod 3 and 5",survivors)
    points=[(-25,0),(-9,0),(0,0),(-15,30),(-15,-30),(15,120),(15,-120)]
    assert all(y*y==z*(z+9)*(z+25) for z,y in points)
    for p in (7,11):
        assert len({0, -9%p, -25%p})==3
        affine={(z,y) for z,y in product(range(p),repeat=2) if (y*y-z*(z+9)*(z+25))%p==0}
        assert len(affine)==7 and affine=={(z%p,y%p) for z,y in points}
        print(f"E(F_{p}) has {len(affine)+1} points including infinity")
    r=fmpq(19,36)
    n=0
    roots=[]
    for i in range(30):
        n=max(n+1,((r.q-1)//r.p).isqrt()+1)
        assert r>fmpq(1,n*n)
        r-=fmpq(1,n*n)
        if i<=2:
            assert r==fmpq((x-s[i]).numerator,(x-s[i]).denominator)
        if i<12:
            roots.append(int(n))
    assert roots[:7]==list(range(2,9))
    print("19/36 initial roots",roots)
    print("Positive through 30 steps, last root bits",n.bit_length())


if __name__=='__main__':
    assert __debug__
    audit()
