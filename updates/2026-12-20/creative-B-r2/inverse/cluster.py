"""Exact checks for the periodic exchange relation in CLUSTER.md."""
from itertools import product
from flint import fmpz as Z, fmpq as Q


def matrix_product(degrees):
    a,b,c,d=1,0,0,1
    for m in degrees:
        a,b,c,d=a+c,b+d,(m-2)*a+(m-1)*c,(m-2)*b+(m-1)*d
    return a,b,c,d


def audit():
    total=0
    for p in range(1,7):
        for word in product(range(2,6),repeat=p):
            if max(word)==2:
                continue
            a,b,c,d=matrix_product(word)
            assert min(a,b,c,d)>0 and a*d-b*c==1 and a+d>=3
            assert (a+d-1)**2 < (a+d)**2-4 < (a+d)**2
            total+=1
    print("Hyperbolic products checked",total)
    assert matrix_product([3,2])==(2,3,1,2)
    n=[Z(1),Z(2)]
    for i in range(16):
        h=n[-1]**(3-i%2)+1
        u,r=divmod(h,n[-2])
        assert r==0 and u.gcd(n[-1])==1 and u**2>n[-1]**3
        n.append(u)
    print("Alternating exchange roots", [int(z) for z in n[:7]])
    print("Last of",len(n),"roots has bit length",n[-1].bit_length())
    # Independently put an upper bound on the omitted tail and check all strict cuts.
    high=Q(2,n[-1]**3)
    low=Q(0)
    for z in n[:0:-1]:
        high+=Q(1,z*z)
        low+=Q(1,z*z)
        assert Q(1,z*z)<=low<high<Q(1,(z-1)**2)
    assert high<Q(1,2)
    print("Strict greedy cuts verified on the suffix starting at 2, with tail allowance.")


if __name__=="__main__":
    assert __debug__
    audit()
