"""Exact elimination for two-term polynomial blocks with degrees 2,3,3.

See findings.md for the reduction and why this finite search suffices.
Run with python3 inverse/block_search.py. Requires SymPy.
"""

import sympy as sp

t, h, s, u, a, b, c, x = sp.symbols("t h s u a b c x")
N = t**2 + h
S = t**2 + s*t + u
H = N**2 - S
U = t**3 + a*t**2 + b*t + c
W = sp.Poly(S*U**2 - N**2*H, t)
coef = {}
for i, variable in ((7, a), (6, b), (5, c)):
    eq = sp.Poly(W.nth(i).subs(coef), variable)
    assert eq.degree() == 1 and eq.LC() == 2
    coef[variable] = sp.factor(-eq.TC() / eq.LC())

print("SymPy", sp.__version__)
print("U lower coefficients:", coef)
U = U.subs(coef)
W = sp.Poly(W.as_expr().subs(coef), t)
assert W.degree() == 4

def replace_square(expr):
    out = expr.expand().subs(s**2, x)
    assert s not in out.free_symbols
    return out

A = replace_square(W.nth(4))
B = replace_square(W.nth(3) / s)
print("W_4 =", sp.factor(A))
print("W_3/s =", sp.factor(B))

# On s != 0, use x = s^2 > 0 and solve B for h.
assert sp.expand(B.subs(x, 4*u)) == sp.Rational(1, 2)
assert sp.diff(B, h) == x/2 - 2*u
hsol = sp.solve(B, h)[0]

def clear_h(expr):
    # The substitution denominator only vanishes on x = 4u, ruled out above.
    return sp.together(expr.subs(h, hsol)).as_numer_denom()[0]

for name, left, right in (("N,S", N, S), ("N,U", N, U), ("H,U", H, U)):
    R = replace_square(sp.resultant(left, right, t))
    P = sp.Poly(sp.resultant(clear_h(A), clear_h(R), u), x, domain=sp.QQ)
    assert not P.is_zero
    primitive = P.clear_denoms()[1].primitive()[1].as_expr()
    rat_roots = sp.Poly(primitive, x).ground_roots()
    print("s != 0, common root of", name, "implies", sp.factor(primitive), "= 0")
    print("  rational x roots:", sorted(rat_roots))
    assert all(root <= 0 for root in rat_roots)

# On s = 0, parity of H(G) forces G odd, so H(0) = 0, i.e. u = h^2.
C = sp.factor(A.subs({x: 0, u: h**2}))
print("s = 0, W_4 with u=h^2:", C)
assert sp.expand(C + (h-1)**3 * (3*h+1)/4) == 0
for h0 in (sp.Integer(1), -sp.Rational(1, 3)):
    w = W.as_expr().subs({s: 0, h: h0, u: h0**2})
    print("  h =", h0, "gives W =", w)
    if h0 == 1:
        assert w == 0
    else:
        g4 = 1 / w.coeff(t, 2)
        assert g4 == sp.Rational(729, 256)
        assert sp.factorint(g4.p)[3] % 4 != 0
        print("  fourth power required for leading coefficient of G:", g4)
print("No rational polynomial block survives at degrees (2,3,3).")
