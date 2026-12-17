"""Exact elimination certificate for the degree (2,4,3) rational telescope.

Requires Python 3 and SymPy. No search range or approximate roots.
Run python3 r2/polynomial/checks.py from the project root.
"""
import sympy as sp

t, B, d, j, J, X = sp.symbols("t B d j J X")
u, v, z, b, p, q, l = sp.symbols("u v z b p q l")


def five():
    G = t*(t+1)**2
    P = t*(t+1)**2*(t+2)**2
    assert (G.subs(t, -2), sp.diff(G, t).subs(t, -2)) == (-2, 5)
    assert sp.expand(G+2 - (t+2)*(t**2+1)) == 0
    product = (t+2)*(t**2+1)*(G+1)
    assert ((t+2)**2 * P.subs(t, G) - P*product**2).expand() == 0
    assert all(sp.Poly(poly, t, domain=sp.QQ).is_irreducible for poly in (t**2+1,G+1))
    residue = sp.rem(P, (t**2+1)**2,t)
    assert residue == 11*t**3 + 3*t - 6
    print("f=5 | N U up to scalar:", sp.factor(product))
    print("f=5 | P mod (t^2+1)^2:", residue)


def six():
    h = (d+1)/2-B**2
    N = t**2+h
    Q = (t+B)*N+(t-B)
    R = (t+B)**2 + 2
    T = N**2*R-Q**2
    assert (T-((d+1)*N-(t-B)**2)).expand()==0
    assert sp.Poly(T,t).LC()==d
    Z = t**4+u*t**3+v*t**2+z*t+b
    H = t**3+p*t**2+q*t+l
    A = sp.Poly(T*Z**2-d*N**2*Q**2-J*(H**2+2*j**2),t)
    C = sp.Poly(H**3-2*B*j*H**2+(h+B**2+1)*j**2*H-2*B*j**3-N*Q*Z,t)
    assert A.degree()==9 and C.degree()==8
    assert (j**3*Q.subs(t, H/j-B)-N*Q*Z-C.as_expr()).expand()==0

    # All divisions below use only constants or d, known to be nonzero.
    def numerator(expr):
        value, den = sp.cancel(expr).as_numer_denom()
        assert den.free_symbols <= {d} and sp.Poly(den,d).length()==1
        return value

    solved = {}
    def solve_linear(coefficient, var, slope):
        eq = sp.Poly(coefficient.xreplace(solved),var)
        assert eq.degree()==1 and sp.cancel(eq.LC()-slope)==0
        answer = sp.factor(-eq.TC()/eq.LC())
        numerator(answer)
        solved[var]=answer

    for i,var in zip((9,8,7,6),(u,v,z,b)):
        solve_linear(A.nth(i),var,2*d)
    for i,var in zip((8,7,6),(p,q,l)):
        solve_linear(C.nth(i),var,3)
    solve_linear(C.nth(5),J,-1/(2*d))
    # The previously solved constant b contains J.
    solved[b] = solved[b].subs(J, solved[J])
    for poly in (A,C):
        for i in range(poly.degree(),5 if poly is A else 4,-1):
            assert numerator(poly.nth(i).xreplace(solved))==0
    print("f=6 | pivots verified: 2d (4), 3 (3), -1/(2d) (1)")

    def primitive(expr,*variables):
        return sp.Poly(expr,*variables,domain=sp.ZZ).primitive()[1].as_expr()

    def residual(poly,i,odd=False,even_case=False):
        value=numerator(poly.nth(i).xreplace(solved))
        if even_case:
            value=numerator(poly.nth(i).xreplace(solved).subs(B,0))
            assert value.free_symbols <= {d}
            return primitive(value,d)
        if odd:
            value=sp.Poly(value,B).exquo(sp.Poly(B,B)).as_expr()
        value=value.expand().subs(B**2,X)
        assert value.free_symbols <= {d,X}
        return primitive(value,X,d)

    # B=0. Only A_4 and A_2 are needed.
    aa = residual(A,4,even_case=True)
    ab = residual(A,2,even_case=True)
    assert sp.gcd(aa,ab)==1
    print("f=6, B=0 | residual degrees:",sp.degree(aa,d),sp.degree(ab,d),"gcd=1")

    # B!=0. Eliminate X=B^2 by all three pairwise resultants.
    e = [residual(C,4,odd=True), residual(A,5,odd=True), residual(A,4)]
    sizes = [(int(sp.degree(v,X)),int(sp.degree(v,d))) for v in e]
    assert sizes==[(2,7),(2,7),(3,9)]
    print("f=6, B!=0 | residual bidegrees in X,d:",sizes)
    res = [sp.resultant(e[i],e[k],X) for i,k in ((0,1),(0,2),(1,2))]
    g = sp.Poly(sp.gcd(sp.gcd(res[0],res[1]),res[2]), d).monic().as_expr()
    assert (g-d**4*(d+1)**4).expand()==0
    print("f=6, B!=0 | resultant degrees:",[sp.degree(a,d) for a in res])
    print("f=6, B!=0 | monic resultant gcd:",sp.factor(g))
    assert sp.expand(N.subs({t:B,d:-1}))==0 and sp.expand(Q.subs({t:B,d:-1}))==0


if __name__=="__main__":
    assert __debug__
    print("SymPy",sp.__version__)
    five()
    six()
    print("All algebraic certificates passed.")
