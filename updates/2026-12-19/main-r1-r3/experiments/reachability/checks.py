"""Exact finite replays. No height theorem, asymptotic bound, or disproof is checked."""
from fractions import Fraction
from math import gcd, isqrt
import sympy as S

x, u, q, k, t, a, b = S.symbols("x u q k t a b", positive=True)
def zero(expr):
    assert S.cancel(expr) == 0, expr

def departure():
    c = (k - 1)/2
    lam = c**2/k
    r = 1/(q**2*(u**2-1)) - 1/(q*u)**2 - 1/(q*(u**2+c))**2
    zero(r - (k*u**2+c**2)/(q**2*u**2*(u**2-1)*(u**2+c)**2))
    zero(1/r - q**2/k*(u**2-1)*(u**2+c)**2/(1+lam/u**2))
    anti = (u**2+c)/S.sqrt(1+lam/u**2)
    anti0 = u**2+c-lam/2+(3*lam**2/8-c*lam/2)/u**2
    zero(S.series(anti,u,S.oo,4).removeO()-anti0)
    D = 1/k
    B = (3-6*D-D**2)/(8*D)
    zero(B-c+(1+lam)/2)
    zero(S.series(S.sqrt(u**2-1)*anti,u,S.oo,1).removeO()-u**3-B*u)
    small = {(Q,isqrt(M)) for Q in range(2,9) for X in range(Q)
             if (M := (Q**2-2*X**2)%(2*Q)) and isqrt(M)**2==M}
    assert small == {(3,1),(6,2)}
    z = x**3-(x-1)/2
    r4 = 1/(x**2-1) - 1/x**2 - 1/x**4 - 1/z**2
    zero(1/r4-(x-1)*4*x**4*z**2/(4*x**2-3*x+1))
    P = x**4+3*x**3/8-53*x**2/128+311*x/1024+S.Rational(4019,32768)
    first = S.Rational(9005,262144)/x
    zero(S.series(2*x**2*z/S.sqrt(4*x**2-3*x+1), x,S.oo,2).removeO()-P-first)
    print("Pell departure formulas verified. Small (Q,m) =",sorted(small))
    print("Fourth inverse root divided by sqrt(x-1), first omitted term =", first)

def coefficients():
    h = S.symbols('h')
    f = S.log((S.exp(h)-a)/(1-a))
    zero(f.diff(h).subs(h,0)-1/(1-a))
    zero(f.diff(h,2).subs(h,0)+a/(1-a)**2)
    zero(S.series(S.log((S.exp(h)-1)/h),h,0,3).removeO()-h/2-h**2/24)
    zero(S.series(S.exp(h)/(S.exp(h)-1)**2,h,0,1).removeO()-h**-2+S.Rational(1,12))
    # A binomial near a zero is A z^a (e^(ah)-e^(-ah)), where (A z^a)^2 = -AB.
    zero(S.series(1/(b*(S.exp(a*h)-S.exp(-a*h))**2),h,0,0).removeO() -
         1/(4*b*a**2*h**2))
    print("First two logarithmic coefficients and binomial principal parts verified.")

def multipliers():
    # The difference equations in k plus zero total uniquely fix the DFT.
    for n in range(2,181):
        H = [Fraction(0)]+[1-Fraction(2*j,n) for j in range(1,n)]
        V = [Fraction(1-n*n,12*n*n)+Fraction(j*(n-j),2*n*n) for j in range(n)]
        assert sum(H)==sum(V)==0
        for j in range(n):
            assert H[j]-H[j-1] == int(j in (0,1))-Fraction(2,n)
            assert V[j]-V[j-1] == (H[j]-int(j==0)+Fraction(1,n))/(2*n)
    print("Exact discrete Fourier multiplier recurrences checked for 2 <= n <= 180.")

def phases():
    # For reduced p/b, the b_j-spaced lifts of all p phases cover 1/b each.
    tested = 0
    for p in range(1,33):
        for den in range(1,32):
            if gcd(p,den)!=1: continue
            phases = [Fraction(den*(2*k+1),2*p) % 1 for k in range(p)]
            assert len(set(phases))==p
            assert (0 in phases)==(den%2==0)
            assert all((v.denominator%2==0)==(den%2==1) for v in phases)
            if den%2==0:
                assert set(phases)=={Fraction(k,p) for k in range(p)}
            tested += 1
    print("Phase checks for",tested,"reduced frequency pairs.")

if __name__ == "__main__":
    departure()
    coefficients()
    multipliers()
    phases()
