"""Exact cofactor counterexample, threshold boundary and local sieve densities."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm

roots = [4, 3<<3, 3<<6, 3<<12, 3<<24, 7<<50, 21<<109, 21<<212]
x = sum(F(1,n*n) for n in roots)
assert F(1,20)<x<F(1,12) and x.denominator == 2**424
r = x
for n in roots:
    assert 1+isqrt((r.denominator-1)//r.numerator)==n
    r -= F(1,n*n)
assert r==0
H = lcm(2**212,*roots[:-2])
D = 7
N,K = roots[-2:]
assert H==K and N//gcd(N,H)==K//gcd(K,H)==1
assert N//D%3==K//D%3==0
assert pow(((H//N)**2+(H//K)**2)%7,3,7)==6
print("Exact greedy input with denominator 2^424, D2=7, D1=1, Q=1. Both cofactors retain 3.")
# N=2W²+1 is possible for the greedy pair inequality at the boundary.
for w in range(2,501):
    n = 2*w*w+1
    k = n*w
    assert F(1,n*n)+F(1,k*k)<F(1,(n-1)**2)
    n += 1
    k = n*w
    assert F(1,n*n)+F(1,k*k)>=F(1,(n-1)**2)
print("Exact upper threshold checked for W=2..500 (pair inequality only).")
total=0
for p in range(3,500,4):
    if any(p%d==0 for d in range(2,isqrt(p)+1)):
        continue
    sq={i*i%p for i in range(p)}
    for c in range(p):
        assert sum((b*b+c*c)%p in sq for b in range(p)) == ((p-1)//2 if c else p)
        total+=1
print("Inert local sieve counts verified at",total,"prime and residue pairs.")
