"""Replay both reduced denominator tests on strict prefixes with exact integers."""
from flint import fmpz as Z


def den(a,b):
    assert b>0
    return b // a.gcd(b)


def run(steps=25):
    q=Z(2)**87
    A,M=Z(2),Z(2)**44
    n=1+(M*M//A).isqrt()
    print('pair index | bits of n, k, paired denominator, completion defect | gcd')
    for i in range(steps):
        assert A*(n-1)**2 < M*M < A*n*n
        C=A*n*n-M*M
        H=M*n
        k=(H*H//C).isqrt()
        assert C*k*k<H*H<C*(k+1)**2
        G=H*H-C*k*k
        D=den(G,(n*k)**2)
        assert D==den(M*M*(n*n+k*k),(n*k)**2)
        # k*(S_{i+1} + 1/k²) = k/q + G/(k*H²)
        delta=den(k*k*H**2 + q*G, q*k*H**2)
        assert D>1 and n<500*256**i*D**2 and k**2<2*q*delta
        print(i, *(x.bit_length() for x in (n,k,D,delta)), n.gcd(k))
        A,M,n=C,H,k+1
    print('Both tests verified on',steps,'pairs. No conclusion beyond this prefix.')


if __name__=='__main__':
    assert __debug__
    run()
