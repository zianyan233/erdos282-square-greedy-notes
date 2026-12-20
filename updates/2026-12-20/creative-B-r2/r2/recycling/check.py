"""Finite exact checks of the post-hit formula. Requires only the Python standard library."""

from fractions import Fraction as Q
from math import gcd, isqrt, lcm


def cost_after(k, B):
    """Reduced denominator of B*(1/k^2 - 1/(k+1)^2) - 1/B."""
    L = k * (k + 1)
    H = 2 * k + 1
    return (B*L*L) // gcd(H*B*B - L*L, B*L*L)


def best(k):
    h = isqrt(2*k+1)
    if h*h == 2*k+1:
        return h
    return (k+1) // gcd(2, k+1)


def samples():
    tested = diag = exc = 0
    for k in range(15, 181):
        L = k*(k+1)
        H = 2*k+1
        for B in range(1, 2*L+1):
            d = cost_after(k, B)
            tested += 1
            assert d >= best(k)
            if d <= k:
                assert B == L or B*B == H*L*L
                diag += B == L
                exc += B != L
        assert cost_after(k, L) == (k+1)//gcd(2,k+1)
        s = isqrt(H)
        if s*s == H:
            assert cost_after(k, s*L) == s == best(k)
            exc += 1
            tested += 1
    print('tested',tested,'post-hit pairs with 15 <= k <= 180')
    print('D <= k on diagonal',diag,'and exceptional', exc)

def arithmetic():
    count = 0
    for k in (15, 16, 24, 31, 40, 63, 84, 105, 1215, 2**44, 2**100+1, (1234567890123456789**2-1)//2):
        L = k*(k+1)
        H = 2*k+1
        for B in {1, 2, k-1, k, k+1, L, L*isqrt(H), L*H, 3*L*H, 5*L, 7*L+13}:
            for x in (Q(1,2**87), Q(3,67), Q(10,103), Q(1,k*k)):
                S = x-Q(1,k*k)+Q(1,(k+1)**2)
                defect = (B*S+Q(1,B)).denominator
                d = (B*(x-S)-Q(1,B)).denominator
                q = x.denominator*defect
                assert d == cost_after(k,B) and q%d == 0
                assert q*B%L == 0 and q*L%B == 0
                U, V = q*B//L, q*L//B
                assert U*V == q*q
                assert (U*H-V)%L == (V*H-U)%L == 0
                assert d >= best(k) and d*d >= H
                assert q>k or B==L or B*B==H*L*L
                assert 2*q>k or B*B==H*L*L
                count += 1
    print('exact rational tests at varying inputs', count)

def orbit(limit=22):
    x = Q(1,2**87)
    r = x
    L = 1
    print('i nbits Bbits defectbits')
    for i in range(limit):
        n = isqrt(r.denominator//r.numerator)+1
        assert Q(1,n*n)<r<Q(1,(n-1)**2)
        r -= Q(1,n*n)
        L=lcm(L,n)
        d = ((x-r)*L+Q(1,L)).denominator
        print(i,n.bit_length(),L.bit_length(),d.bit_length())
    print('Only the finite prefix was tested.')

if __name__=='__main__':
    assert __debug__
    samples()
    arithmetic()
    orbit()
