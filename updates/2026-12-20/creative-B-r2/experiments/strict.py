"""Replay the integer sequence in proofs/StrictOrbit.lean exactly."""
from flint import fmpz as Z
import argparse

def replay(steps):
    a,m=Z(2),Z(2)**44
    n=(m*m//a).isqrt()+1
    assert n==12439554047902 and m*m > a*(n-1)**2
    print("index  n_bits   A_bits   M_bits   shifted_gcd  history_gcd  actual_n_if_small")
    top=max_hist=max_prod=Z(0)
    for i in range(steps):
        mm=m*m
        assert n>0 and a>0 and m>0
        assert a*(n-1)**2 < mm < a*n*n
        assert m<=4**i*n*n and (4*16**i)**5 <= n
        hist=n.gcd(m)
        a,m=a*n*n-mm,m*n
        n1=(m*m//a).isqrt()+1
        g=n.gcd(n1-1)
        top=max(top,g)
        max_hist=max(max_hist,hist)
        max_prod=max(max_prod,hist*g)
        assert hist*g<n
        assert n**3 < 4*n1**2
        assert g**5 <= n and 4*16**i*g**4 <= n
        assert m % (n1-1) != 0
        assert a*(n1-1)**2 < m*m
        print(f"{i:5}  {n.bit_length():7}  {a.bit_length():7}  {m.bit_length():7}  {str(g):>12} {str(hist):>12}  {n if n.bit_length()<96 else ''}",flush=True)
        n=n1
    print(f"Checked {steps} adjacent pairs, max shifted gcd {top}, n_{steps} bits {n.bit_length()}.")
    print(f"Max history gcd {max_hist}, max product of the two gcds {max_prod}.")
    print("A_bits and M_bits refer to the state after the displayed subtraction.")
    print("All checks concern a finite prefix.")

if __name__=="__main__":
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument("--steps",type=int,default=30)
    replay(p.parse_args().steps)
