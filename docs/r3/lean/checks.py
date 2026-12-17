"""Exact checks of the three-root construction and prime-power accounting."""
from fractions import Fraction
from itertools import combinations_with_replacement, combinations
from math import gcd, isqrt, lcm, prod

assert __debug__


def pell(count=128):
    a, b = 1, 1
    reduced = set()
    for i in range(1, count+1):
        a,b = 99*a+140*b,70*a+99*b
        assert a*a+1 == 2*b*b and a%7 == 1
        n = (4*a*a+3)//7
        g = b*(4*a*a+1)
        A = 7*a*n
        assert n < g < g*A and 2*g*g == A*A+1
        assert n**3 <= g*g and g**3 <= (g*A)**2
        x = Fraction(1,n*n)+Fraction(2,A*A)
        assert x == Fraction(49*a*a+2,A*A)
        assert x.denominator <= A*A and 4*A*A < 343*n**3 and x.denominator < 2*n**4
        reduced.add(A*A//x.denominator)
        for j in [n,g,g*A]:
            assert isqrt((x.denominator-1)//x.numerator)+1 == j
            x -= Fraction(1,j*j)
        assert x == 0
        if i == 1:
            print(f'First triple {n}, {g}, {g*A}.')
    print(f'Checked {count} Pell triples. Last root bit length {(g*A).bit_length()}.')
    print('Observed reduction factors', sorted(reduced))


def exp(n,p):
    k=0
    while n%p == 0:
        n //= p
        k += 1
    return k


def mass():
    nwords, extra_words, absent_inert, full_words = 0,0,0,0
    for r in range(1,6):
        for ns in combinations_with_replacement(range(1,17),r):
            q=sum((Fraction(1,n*n) for n in ns), Fraction()).denominator
            L, U, T, s, t= lcm(*ns), 1, 1, 1, 1
            for p in (2,3,5,7,11,13):
                e,f=exp(L,p), exp(q,p)
                assert f <= 2*e
                s *= p**(f//2)
                if f==2*e:
                    U*=p**e
                elif p%4==3:
                    T*=p**e
                    if f%2: t*=p
            assert s%U == T%t == 0
            assert U*prod(ns) % (L*L*T) == 0
            for i,n in enumerate(ns):
                L2=lcm(*(ns[:i]+ns[i+1:]))
                assert lcm(U,L2)%L == 0
                assert s%(n//gcd(n,L2)) == 0
            for i,j in combinations(range(r),2):
                L3=lcm(*(ns[:i]+ns[i+1:j]+ns[j+1:]))
                assert L3%T == 0
            nwords+=1
            extra_words+=T>1
            full_words+=U>1
            absent_inert+=T>1 and gcd(q,T)==1
    assert absent_inert
    print(f'Checked {nwords} root multisets, {extra_words} with T>1, {absent_inert} with T>1 prime to q, {full_words} with U>1.')


if __name__ == '__main__':
    pell()
    mass()
