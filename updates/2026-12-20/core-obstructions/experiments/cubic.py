"""Exact elimination on the (3,5,3,6) lower face.

Parameters a,b here are coefficients of the quadratic S after the change
of variable Q=t²+1.  The rational parameter b must be < 1/4.  The case b=0
is eliminated separately by the leading-coefficient cube obstruction.
"""

import sympy as sp
from flint import fmpz_mpoly_ctx

a, b, t = sp.symbols("a b t")
ctx = fmpz_mpoly_ctx.get(["a", "b", "t"])


def integral(f):
    # Clear only *constant* denominators.
    g = sp.Poly(f, a, b, t, domain=sp.QQ).clear_denoms(convert=True)[1]
    return ctx.from_dict({k: int(v) for k, v in g.terms()})


def even(f):
    # Restrict this part of the argument to a != 0. Remove the common
    # a-power, and use a^2 as the new elimination variable.
    k = min(i for (i, _, _), _ in f.terms())
    assert all((i-k) % 2 == 0 and h == 0 for (i, j, h), _ in f.terms())
    return ctx.from_dict({((i-k)//2, j, h): v for (i, j, h), v in f.terms()})


def eliminate():
    S = t**2+a*t+b
    Q = t**2+1
    N = t*S+(t+a)/2
    H = Q*S**2
    K = sp.expand(N**2-H)
    l, v, w = sp.Poly(K, t).all_coeffs()
    assert l == sp.Rational(1, 4)-b

    # Z = l^5 times the polynomial part of (N^2-K/2)*sqrt(l/K).
    # If U is a solution, Z = ± l^5 sqrt(l) U.  C[i] is l^i times
    # coefficient i of (1+v*x/l+w*x²/l)^(-1/2).
    C = [sp.Integer(1)]
    for i in range(1, 7):
        before = C[-2] if i > 1 else 0
        C.append(sp.expand((-(2*i-1)*v*C[-1]-(2*i-2)*l*w*before)/(2*i)))
    W = sp.Poly(N**2-K/2, t)
    r = [sp.expand(sum(W.nth(6-j)*C[i-j]*l**j for j in range(i+1)))
         for i in range(7)]
    Z = sum(t**(5-i)*l**(5-i)*r[i] for i in range(6))
    T = sp.Poly(K, t, a, b)*sp.Poly(Z, t, a, b)**2 - sp.Poly(l**11*H*N*N, t, a, b)
    # Also verify by ordinary polynomial arithmetic: degrees 12..7 vanish
    # identically and degree 6 vanishes iff r[6] = 0 when l != 0.
    assert T.degree(t) == 6
    coeff = [sp.Poly.from_dict({(i,j): c for (d,i,j),c in T.terms() if d == k},
                               a,b).as_expr() for k in range(7)]
    assert sp.expand(coeff[6]+2*l**5*r[6]) == 0
    V = sum(coeff[k]*t**k for k in range(5))
    assert sp.expand(V.subs(b, 0) - (a+t)**4/2**28) == 0
    assert sp.expand((4*V-l**11*K**2).subs(b,0)) == 0
    R = sp.cancel(r[6]/b**2)
    assert R.is_polynomial(a,b)
    assert sp.expand(R.subs(a,0)+(2*b-3)*(2*b-1)**3*(4*b-1)**3/16384) == 0

    # Every zero of V belongs to a pairwise intersection of H,N,Z.
    # A simple zero of V must have odd multiplicity in H, hence must
    # be one of the two zeros of Q. Thus the quartic has a multiple root.
    R = even(integral(R))
    D = even(integral(V).discriminant("t"))
    d = D.resultant(R, "a")
    assert d.degrees() == (0, 371, 0)
    print("Cubic discriminant elimination degree", d.degrees()[1])
    Z = integral(Z)
    for name, f, g in (("H,N", integral(H), integral(N)), ("S,Z", integral(S), Z),
                       ("Q,Z", integral(Q), Z), ("N,Z", integral(N), Z)):
        common = even(f.resultant(g, "t")).resultant(R, "a")
        gcd = d.gcd(common)
        assert not gcd.is_zero()
        factors = [(str(f), e) for f, e in gcd.factor()[1]]
        assert all(f in {"b", "2*b - 1", "4*b - 1"} for f, _ in factors)
        print("Cubic", name, "gcd factors", factors)
    print("Only b=0 survives b<1/4. There 4V/l^11=K², impossible by 2-adic order.")


if __name__ == "__main__":
    assert __debug__
    eliminate()
