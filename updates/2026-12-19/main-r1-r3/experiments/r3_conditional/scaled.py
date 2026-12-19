#!/usr/bin/env python3
"""Exact coefficient tests for the last four roots under the separated-curve hypotheses."""
from sympy import Rational, cancel, expand, gcd, resultant, symbols

z, h = symbols('z h')
Q = Rational


def numerator(value):
    return cancel(value).as_numer_denom()[0]


def coprime(left, right):
    assert gcd(numerator(left), numerator(right)) == 1


def truncated_quotient(B, D, order):
    # P=B/sqrt(D) mod z^(order+1), given B(0)=D(0)=1
    P = 1
    for i in range(1, order + 1):
        P += expand(expand(B**2 - D*P**2).coeff(z, i) / 2) * z**i
    return P


def main():
    # H = 0, use z = sqrt(t)
    B = expand((1 + z*z) * (1 + Q(3, 4)*z*z))
    D = 1 + Q(9, 10)*z*z
    P = truncated_quotient(B, D, 4)
    assert P == 1 + Q(13, 10)*z**2 + Q(213, 800)*z**4
    assert resultant(B, P, z) != 0 and resultant(B, D, z) != 0
    E = expand(D*P**2 - B**2)
    assert E.coeff(z, 6) != 0 and E.coeff(z, 10) != 0
    print('H = 0: fixed truncated polynomial and coprimalities verified')

    # H != 0, use z = sqrt(t) and h = sqrt(2) H.
    A = 1 + Q(3, 4)*z**2 + h*z**3
    B = expand((1 + z*z)*A)
    D = cancel(((2 + z*z)*A**2 - 2*(1 + z*z)**2)/(4*h*z**3))
    P = truncated_quotient(B, D, 4)
    E = expand((D*P**2 - B**2)/z**5)
    assert E.as_poly(z).degree() == 8
    C = resultant(B, P, z)*resultant(B, D, z)
    coprime(P.coeff(z, 3), P.coeff(z, 4))
    coprime(E.coeff(z, 0), E.coeff(z, 1))
    coprime(C, P.coeff(z, 4))
    coprime(C, E.coeff(z, 0))
    r = [1]
    for i in range(1, 6):
        r.append(cancel((E.coeff(z, i)/E.coeff(z, 0) -
                         sum(r[j]*r[i-j] for j in range(1, i)))/2))
    coprime(C, r[5])
    print('H != 0: all five polynomial gcds verified over the rationals')


if __name__ == '__main__':
    main()
