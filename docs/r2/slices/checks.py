"""Finite exact tests for S2, G2/G3 and (9)-(10). Python standard library."""
from fractions import Fraction as F
from itertools import permutations, product, combinations
from math import gcd, isqrt, prod
from functools import lru_cache

def layers():
    # Indices 9,10 represent two vertices in the final tail group.
    bins=[({3,7},1)]
    for a,b in combinations([{4},{5,8},{6,9,10}],2):
        bins.append((a|b,F(1,2)))
    cnt=0
    for z in product(range(2),repeat=12):
        a=sum(z[:3]); b=sum(z[3:-1]); tail=z[-1]
        if a+b+tail<2:continue
        s=max(0,a-1)
        score=0
        Y={i for i in range(3,11) if z[i]}
        for I,w in bins:
            D=z[0] and bool(Y&I)
            H=z[0] and not (z[1] or z[2] or tail) and Y<=I
            score+=w*(D+2*H)
        assert score>=3*z[0]-5*s-b+a-4*int(bool(a and tail))
        cnt+=1
    for x in [F(45,19),F(12,5),F(159,65)]:
        u,v,t=x-1,x*F(2,3)-1,x*F(4,9)-1
        A=u+v+t
        V=x*F(8,9)
        B=3*u-5*(A-2)-2*V+A-F(5,2)*(u+t-1)
        assert B==F(53,2)-F(65,6)*x>=0
    assert 3*F(27,8)*(1-F(2,3)**4)-5==F(25,8)
    print("S2 valuation layers including unbounded tails:",cnt)
    print("S2 threshold 159/65 and fourth-root pattern cost 25/8 checked")

def graphs():
    # Squared labels. Iterate all edge weights 0,1,2,3 on four vertices.
    es=list(combinations(range(4),2)); orders=list(permutations(range(4)))
    for k in range(1,201):
        assert sum(min(2*j,k-j) for j in range(k+1))==k*k//3
        assert sum(min(j,k-j) for j in range(k+1))==k*k//4
    cnt=0
    for z in product(range(4),repeat=len(es)):
        T=sum(z)
        if not T:continue
        g=[[0]*4 for _ in range(4)]
        for (i,j),v in zip(es,z):g[i][j]=g[j][i]=v
        def save(perm):
            ans=0
            for k,i in enumerate(perm):
                u=sum(g[i][j] for j in perm[:k])
                w=sum(g[i][j] for j in perm[k+1:])
                ans+=min(2*u,w)
            return ans
        samples=[save(o) for o in orders]
        M=sum(max(row) for row in g)
        assert 3*sum(samples)>=len(orders)*(2*T-M)
        @lru_cache(None)
        def best_matching(nodes):
            if len(nodes)<2:return 0
            return max(g[i][j]+best_matching(tuple(k for k in nodes if k not in (i,j)))
                       for i,j in combinations(nodes,2))
        best=max(max(samples),best_matching(tuple(range(4))))
        assert 4*best>=T
        assert 4*T-3*best<=0 or (4*T-3*best)**2<=10*T*T
        cnt+=1
    print("G2/G3 finite graph tests:",cnt,"nonzero weighted graphs,",len(orders),"orders per graph")
    print("G2/G3 superlevel identities: k=1..200")

def lifted_units(p,exps):
    E=max(exps); mod=p**(2*E)
    peaks=[j for j,e in enumerate(exps) if e==E]
    units=[1]*len(exps)
    # Force the p-adic sum to be p^(2E-1) modulo p^(2E).
    fixed=sum(p**(2*(E-e)) for j,e in enumerate(exps) if j not in peaks[-2:])
    table={pow(a,-2,mod):a for a in range(1,mod) if a%p}
    for value,a in table.items():
        b=table.get((mod//p-fixed-value)%mod)
        if b is not None:
            units[peaks[-2]]=a; units[peaks[-1]]=b
            return units
    raise AssertionError("no lift")

def pattern():
    # Construct strict greedy words on a denominator divisible exactly once
    # by each of 3,7,11. Other prime factors of q are allowed.
    exps={3:[2,1,2,0,2,0],7:[1,2,1,2,0,2],11:[1,1,1,1,1,0]}
    units={p:lifted_units(p,L) for p,L in exps.items()}
    digits=[]; stripped=[]
    for i in range(6):
        n,M=0,1
        for p,L in exps.items():
            e=L[i]; m=p**(2*max(L)+e)
            n+=M*((p**e*units[p][i]-n)*pow(M,-1,m)%m)
            M*=m
        lo=isqrt(digits[-1]**3)+1 if digits else 3
        n+=M*max(0,(lo-n+M-1)//M)
        digits.append(n)
        stripped.append(n//prod(p**L[i] for p,L in exps.items()))
        assert gcd(stripped[-1],prod(exps))==1
    r=F()
    for n in reversed(digits):
        r+=F(1,n*n)
        assert F(1,n*n)<=r<F(1,(n-1)**2)
    p0,q=r.numerator,r.denominator
    for p,L in exps.items():
        assert q%p==0 and q%(p*p)
        mod=p**(2*max(L))
        W=sum(p**(2*(max(L)-e))*pow(n//p**e,-2,mod)
              for n,e in zip(digits,L))%mod
        assert W==mod//p and (q//p)*(W//(mod//p))%p==p0%p
    low=0; simultaneous=0
    for perm in permutations(range(6)):
        piv={p:next(j for j in reversed(perm) if L[j]) for p,L in exps.items()}
        for i in range(6):
            simultaneous+=list(piv.values()).count(i)>1
        for p,L in exps.items():
            E=max(L); i=piv[p]; v=L[i]; mod=p**(2*v-1)
            low+=v<E
            # Every other selected p-multiple occurs earlier in this permutation.
            W=sum(p**(2*(E-L[j]))*pow(digits[j]//p**L[j],-2,p**(2*E))
                  for j in perm[:perm.index(i)] if L[j])
            assert W%p**(2*(E-v))==0
            rhs=-(W//p**(2*(E-v)))%mod
            assert rhs==pow(digits[i]//p**v,-2,mod)
            assert sum(pow(a,-2,mod)==rhs for a in range(1,mod) if a%p)==2
    assert low and simultaneous
    print("Joint prime recovery: 720 orders, nonmaximal pivots",low,
          "simultaneous pivot events",simultaneous,"last root bits",digits[-1].bit_length())

if __name__=="__main__":
    layers()
    graphs()
    pattern()
