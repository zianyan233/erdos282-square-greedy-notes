"""Finite, independent checks for the new orbit, tensor and height calculations."""
import csv
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from itertools import product
import sympy as sy
from sympy.matrices.normalforms import smith_normal_form

assert __debug__
data = list(csv.DictReader(Path(__file__).with_name("orbits.csv").open()))
cols = list(data[0])
assert len(data) == 160
by_q = {q: [tuple(int(r[c]) for c in cols) for r in data if int(r['q']) == q]
        for q in [2,3,5,7]}
for q, rows in by_q.items():
    assert [t[1] for t in rows] == list(range(40))
    r = F(1,q)
    M, old = q, 0
    for i, t in enumerate(rows[:23]):
        # Work with reduced fractions. Find the least denominator root after
        # subtraction by direct enumeration of admissible cancellation factors.
        w, v = r.denominator, r.numerator
        assert M*M % w == 0
        a = v*(M*M//w)
        n = max(old+1, isqrt((w-1)//v)+1)
        assert n == old+1 or F(1,(n-1)**2)>r
        gap = n*n-1/r
        g = gcd(M,n)
        r -= F(1,n*n)
        assert r > 0
        L = lcm(M,n)
        d = max(j for j in range(1,g+1) if g%j == 0 and (L//j)**2 % r.denominator == 0)
        M2 = L//d
        b = r*M2*M2
        assert b.denominator == 1 and gap*a == (g*d)**2*b
        assert t == (q,i,n.bit_length(),a.bit_length(),M.bit_length(),g,d,n%1000000007,
                     int(gap**2 >= n),int(g**8 <= n),int(b>=a),1)
        old, M = n, M2
    assert all(t[-1] for t in rows)
    start = 1+max(t[1] for t in rows if not all(t[8:]))
    assert start == {2:11,3:8,5:7,7:6}[q]
    print(f'1/{q} exact Python Fraction matched i=0..22. GMP i=0..39 positive. '
          f'All three bounds hold i={start}..39. n_39 has {rows[-1][2]} bits.')
assert all(t[-2] for t in by_q[2][7:])
assert [(t[0],t[1],t[6]) for t in sum(by_q.values(),[]) if t[6] != 1] == [(3,8,3),(3,17,2),(3,20,2)]

def check_matrix(u):
    C = sy.Matrix([[u[0]]])
    for t in u[1:]:
        I = sy.eye(C.rows)
        C = C.row_join(t*I).col_join((-t*I).row_join(C.T))
    d = 2**(len(u)-1)
    S = sum(t*t for t in u)
    assert gcd(*u) == 1 and C*C.T == S*sy.eye(d)
    assert abs(C.det()) == S**(d//2)
    diagonal = smith_normal_form(C, domain=sy.ZZ).diagonal()
    assert [abs(t) for t in diagonal] == [1]*(d//2)+[S]*(d//2)
count = 0
for k in range(2,6):
    for u in product(range(1,4),repeat=k):
        if gcd(*u) == 1:
            check_matrix(u)
            count += 1
for u in [(3,4),(1,1,2,3),(7,24,5,12,6)]:
    check_matrix(u)
    count += 1
print(f'CC^T, determinant and Smith form verified for {count} primitive vectors (2..5 coordinates).')

e, rho = F(1,100), F(32,243)
assert [1/(1-4*F(2,3)**(m-1)) for m in [5,6]] == [F(81,17),F(243,115)]
for x in [F(9,4),F(7,3)]:
    margin = 1-e-(4+2*e)*rho-(1+e)/x
    assert margin > 0
    print(f'Six-root abc margin at x={x}: {margin}')
assert 4*F(2,3)**7+F(1,2)/F(9,4) < F(1,2)
assert 4*F(2,3)**6 < F(1,2)
eta = (4-3*F(9,8))/(1+F(7,2)*F(9,8))
assert eta == F(10,79)
assert 2*4 < 16*(1-eta/16)
a,b,c,x,y,T = sy.symbols('a b c x y T',nonzero=True)
eq = a*x**4-b*x**2+c-b*y**2
lam = a*c/b**2
z = b/(a*x**2)
assert sy.cancel(lam*z**2-c/(a*x**4)) == 0
t = 1/z
assert sy.cancel((t*y/x)**2-(t**3-t**2+lam*t)+eq*a**2*x**2/b**3) == 0
assert sy.expand(eq.subs({a:1,b:4,c:4,y:x**2/2-1})) == 0
for D in range(10):
    for i in range(D+1):
        for j in range(D-i+1):
            assert sy.cancel((a*T**2)**D*(-b/(a*T))**i*(c/(a*T**2))**j
                             -(-b)**i*c**j*a**(D-i-j)*T**(2*D-i-2*j)) == 0
print('Height arithmetic, conic and cubic substitutions, singular family and clearing monomials through D=9 passed.')

def check_long_slices():
    # Finite examples of the squarefree construction. The CRT progression
    # fixes a large prime, powers of two, and excludes 2, 3, 5, 7.
    total = 0
    for ell in (11,19,23,31,43,47,59):
        s = 8
        W = 36*2**s*2*3*5*7
        for j in range(100):
            m = W*(pow(W,-1,ell)+ell*j)
            q = m*m-1
            if any(e>1 for e in sy.factorint(q).values()):
                continue
            assert q%ell == 0 and gcd(W,q) == 1 and (q+81)%16 == 0
            x = F(q+81,16*q)
            assert x.denominator == q and F(1,20)<x<F(1,12)
            u = 4*m//9
            T,S = m,1
            seq = [4,u]
            for i in range(s+1):
                assert T*T-q*S*S == 1 and u%2**i == 0
                seq.append(u*T//2**i)
                T,S = 2*T*T-1, 2*T*S
            assert seq[-1] >= m**(2**s)
            for n in seq:
                assert gcd(n,q) == 1 and F(1,n*n)<x<F(1,(n-1)**2)
                x -= F(1,n*n)
            total += 1
            break
    assert total == 7
    print(f'Chebyshev construction: {total} reduced squarefree composite examples with prescribed inert prime, s=8.')
check_long_slices()


def uniform_determinant_exponents():
    # All exponents below are measured in Y=sqrt(X).
    d, eta = F(1,1000), F(1,200)
    n_lo, z_lo, z_hi = 1-d/2, 1-eta, 1+d/2
    m_lo, m_hi = n_lo+1-z_hi/2, 2-z_lo/2
    k_lo, k_hi = F(3,2)*m_lo-2, F('0.28')
    assert (m_lo,m_hi,k_lo)==(F('1.49925'), F('1.5025'), F('.248875'))
    f2_lo, f2_hi = 2-d/2-F(5,2)*z_hi, 2-F(5,2)*z_lo
    assert (f2_lo,f2_hi)==(F('-.50175'),F('-.4875'))
    # Large k. Derivative gap estimates, sum over a and large gaps.
    gap, err = F('.02'), F('-.05')
    assert m_hi-z_lo-2*k_hi < err
    assert z_hi-gap == F('.9805')
    assert z_hi+f2_hi+err-f2_lo+gap==F('.98475') < 1-eta
    # Small k. Determinant size, derivative lower bound and count.
    interval = F('.29')
    w = interval-z_lo
    assert -2-z_lo <= 4*w
    det = 4*z_hi+2*m_hi+10*w
    assert det == F('-.043') < 0
    assert m_hi-2-z_lo-3*k_lo == F('-2.239125') < 2-d/2-F(7,2)*z_hi == F('-1.50225')
    assert k_hi+z_hi-interval == F('.9905') < 1-eta
    assert (1-eta+1+d)/2 == 1-F(1,500)
    assert F(3,2)**5/2 == F(243,64)
    assert F(159,65)-F(7,3) == F(22,195)
    print('Uniform offset exponents: determinant', det,'in Y, exceptions 499/500 in X, root exponent 243/64.')
uniform_determinant_exponents()
