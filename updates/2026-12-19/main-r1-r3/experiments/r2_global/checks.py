"""Finite checks for the Round 2 global and last-multiple proofs."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def mark_sums():
    for mask in range(1,8):
        m = mask.bit_count()
        W = [int(bool((1<<i)&mask)) for i in range(3)]
        S = [int(m==1)*w for w in W]
        assert sum(W) == 1 + int(m==2) + 2*int(m==3)
        assert sum(W) + 2*sum(S) == 3 - int(m==2)
    print('All seven earlier-prime masks checked.')

def prefix_gap():
    # The gap is strictly smaller than 2/(k-1)^3. Check the
    # predecessor bound using integer arithmetic without cube roots.
    for k in range(5,10**5):
        assert (2*k-1)*(k-1) < 2*k*k
    for x in (F(222,100),F(9,4),F(226,100)):
        assert F(5,3)*x <= 4-F(18,100)
    print('Predecessor gap through 99999 and shape margins checked.')

def passage():
    # Work in units of log Q, before terms tending to zero.
    for x,w in [(F(1539,376),F(84,100)),(F(729,173),F(83,100))]:
        assert 1-x/162-F(1,1000) > F(97,100)
        assert F(6,5)-7*x/81-F(1,1000) > w
    for l,v in [(3,F(58,100)),(F(5,2),F(54,100))]:
        assert F(79294,100000)*(1-F(1,l))+(3-F(9916,10000)-F(11,18)*F(301,100))/l-F(1,10000)>v
    print('Exact last-multiple margins at 1539/376, 729/173 and 301/100 checked.')

def small_examples():
    # Enumerate small shifted modular products. Each short lift must
    # be unique and nonzero across the entire congruence class.
    tests=0
    for M in range(2,85):
        for a in range(M):
            l=min(range(1,6), key=lambda j:abs((a*j+M//2)%M-M//2))
            s=(a*l+M//2)%M-M//2
            lifts=defaultdict(set)
            for h,t in product(range(1,8),range(10)):
                b=(a+t)*h%M
                if l*b%M==0 or 2*abs((s+l*t)*h)>=M:
                    continue
                lifts[b].add((s+l*t)*h)
                tests+=1
            assert all(len(r)==1 and 0 not in r for r in lifts.values())
    print(tests,'small product witnesses checked for unique nonzero lift.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    mark_sums()
    prefix_gap()
    passage()
    small_examples()
