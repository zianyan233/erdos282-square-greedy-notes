"""Search polynomial returns over F3 with degree gap 1/4 <= lambda < 1/2."""
from flint import nmod_poly
from flint.utils.flint_exceptions import DomainError
from itertools import product

def polys(d,lc):
    for c in product(range(3),repeat=d):
        yield nmod_poly(list(c)+[lc],3)

def scan(h,j):
    total=square=dividing=0
    offsets=[(Q,Q**3) for Q in polys(j,2)]
    for P in polys(h,1):
        P2=P**2
        P3=P*P2
        for Q,Q3 in offsets:
            S=P2+Q
            if not S.derivative() and not P.derivative():continue
            total+=1
            M=S*S-1
            D2= -S*Q3-M+1
            try:D=D2.sqrt()
            except DomainError:continue
            square+=1
            if (P3*M)%D:continue
            dividing+=1
            N=P3*M//D
            assert S*P3**2*N**2==M**2*(P3**2+N**2)
            print("example",h,j,P,Q,S,P3,N,flush=True)
    print("h,j,checked,square,return",h,j,total,square,dividing,flush=True)
for h in range(1,8):
    for j in range(2,h+1,2):
        if 3*j>2*h:scan(h,j)
