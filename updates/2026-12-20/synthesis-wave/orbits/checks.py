"""Small independent arithmetic checks accompanying ORBITS.md."""
from itertools import product
from math import gcd
from fractions import Fraction
from flint import fmpz as Z
from replay import dyadic_possible


def dyadic_table():
    # Compare the mod-8 rule with primitive square sums modulo 2^9.
    mod = 512
    for E in range(7):
        possible_terms = {(x*x % mod, x % 2) for x in range(1,mod)
                          if x % (2**(E+1))}
        sums = {(0,0)}
        for s in range(1,6):
            sums = {((x+y) % mod,max(b,c)) for x,b in sums
                    for y,c in possible_terms}
            residues = {x for x,b in sums if b}
            for y in range(mod):
                permitted = any((j+4*k-y) % 8 == 0
                                for j in range(1,s+1) for k in range(s-j+1)
                                if (E > 0 or j == s) and (E > 1 or j+k == s))
                assert permitted == (y in residues), (E,s,y)
    for val,unit,s in product(range(-12,7), (1,3,5,7), range(1,6)):
        brute = False
        for E in range(10):
            if val+2*E < 0:
                continue
            y = unit << (val+2*E)
            choices = [1,4,0][:min(E+1,3)]
            brute |= any(1 in terms and (sum(terms)-y) % 8 == 0
                         for terms in product(choices,repeat=s))
        assert brute == dyadic_possible(s,val,unit)
    print('Dyadic criterion checked modulo 512 through E=6, and by enumeration.')


def odd_table():
    for p in range(3,200,2):
        if not Z(p).is_prime():
            continue
        units = {x*x % p for x in range(1,p)}
        pairs = {(x+y) % p for x in units for y in units}
        if p % 4 == 1:
            assert 0 in pairs
        else:
            assert 0 not in pairs
            assert pairs == ({2} if p == 3 else set(range(1,p)))
            assert -1 % p in pairs and -1 % p not in units
    print('Odd-prime residue counts checked through p < 200.')


def five_terms():
    ns = [2*(2**j+1) for j in (4,8,16)] + [2*(2**32+3), 2**64+1]
    r = sum(Fraction(1,n*n) for n in ns)
    assert r.denominator % 2 and r.numerator % 16 == 8
    assert not any(dyadic_possible(s,3,1) for s in range(1,5))
    for n in ns:
        assert Fraction(1,n*n) <= r < Fraction(1,(n-1)**2)
        r -= Fraction(1,n*n)
    assert r == 0
    print('Sharp five-term local bound attained by an exact greedy word.')


def triple(P,Q,u,v,w,prefix=(),wait=()):
    ns = [*prefix, P * 2**u, *wait, P*Q * 2**v, P*Q * 2**w]
    x = sum(Fraction(1,n*n) for n in ns)
    assert x.denominator == 2**(2*w)
    assert 0 < x < Fraction(1,9)
    if prefix:
        assert Fraction(1,20) <= x <= Fraction(1,12)
    assert all(n & (n-1) == 0 for n in (*prefix,*wait))
    assert all(m*m > n**3 for n,m in zip(ns,ns[1:]))
    r = x
    for n in ns:
        assert Fraction(1,n*n) <= r < Fraction(1,(n-1)**2)
        r -= Fraction(1,n*n)
    assert r == 0
    L = P*2**w
    a = sum(Fraction(1,n*n) for n in ns[-2:])*L**2
    g = gcd(ns[-2],L)
    U = L//g
    assert ns[-2]//g == ns[-1]//gcd(ns[-1],L) == Q
    assert a.denominator == 1 and a*Q**2-U**2 == 1
    assert Q**2-(U*U % (Q*Q)) == 1
    assert (L*Q)//ns[-1] == 1 and g % P == 0
    print('Dyadic word verified', P,Q,u,v,w,'length', len(ns), 'input bits',
          x.numerator.bit_length(),x.denominator.bit_length())


def prime_power_examples():
    for e,h in ((1,1),(2,1),(3,1),(1,2),(2,2),(3,3),(4,1)):
        P,Q = 3**e,5**h
        step = 5**(2*h-1)
        d = step
        while d < 4*P**2:
            d += 2*step
        assert pow(4,d,Q**2) == Q**2-1
        goal = -(1+pow(4,d,P**2))*pow(Q,-2,P**2) % (P**2)
        b = next(j for j in range(2*d, 2*d+3**(2*e-1))
                 if pow(4,j,P**2) == goal)
        u = 0 if e == 4 else d//2
        w = u+b
        if e == 4:
            triple(P,Q,u,w-d,w, prefix=(4,16),
                   wait=tuple(2**(20*2**j) for j in range(8)))
        else:
            triple(P,Q,u,w-d,w)


def several_primes():
    # Check the arithmetic on the large exponents symbolically by modular
    # powers. Do not construct 2^d for these examples.
    for ps in ((3,11), (3,11,19), (11,43,59,67)):
        P, H, phi = 1,1,1
        for p in ps:
            assert Z(p).is_prime() and p % 8 == 3
            P *= p
            H *= p*(p-1)//2
            phi *= p*(p-1)
        h = phi
        assert pow(2,H,P**2) == P**2-1
        assert pow(5,h,P**2) == 1
        # d is H*5^(2h-1). Compute d and b only modulo phi.
        dmod = H*pow(5,2*h-1,phi) % phi
        bmod = (2*dmod+(H+1)//2) % phi
        assert pow(4,dmod,P**2) == 1 and pow(4,bmod,P**2) == P**2-2
        print('Several inert primes, checked modulo P²',ps)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    dyadic_table()
    odd_table()
    five_terms()
    prime_power_examples()
    several_primes()
