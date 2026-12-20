"""A separate, coefficient-only check of the cubic (1,2,3), f=3 case.

Only two free variables remain before taking resultants. No Groebner bases.
The independent general odd-degree argument in Block.lean does not use this.
"""

from functools import reduce
import sympy as s

t, b, u, x, c = s.symbols("t b u x c")
# N=t and U monic after a rational affine change and common scaling.
# R=t+v after scalar normalization, S=R*t^2-P has degree one.
# T=S*U^2-t^2*P must have degree three.
w, v = b*u, b*(u+2)
U = t**2+b*t+c
P = (t+v)*t**2 - (t+w)
T = s.Poly((t+w)*U**2-t**2*P, t)
A = T.nth(3)
# J*P(G)=P*t^2*U^2 and J*(G+v)=T.
# Compare degree 9 to get J^2=A^3. Degrees 4 to 8 give
# F_i = 2*v*J*H_i, with H=T^2.
F = T**3-s.Poly(P*t**2*U**2*A**3, t)
H = T**2
assert F.nth(9) == 0
assert s.expand(F.nth(8) + 2*A**2*b*((1-2*u)*c+(u+1)*(u+2)*b**2+2-u)) == 0

# b=0 before introducing u gives R=S, contrary to coprimality.
# u=1/2 would give 15*x/4 + 3/2=0, x=b^2>0.
num, den = (u+1)*(u+2)*x+2-u, 2*u-1
positive = s.Poly((2*u**2+2*u+1)*x+1, x, u, domain=s.QQ)


def reduced(expr):
    expr = s.Poly(s.cancel(expr), b, c, u)
    assert all(i % 2 == 0 for (i, j, k) in expr.monoms())
    # Clear powers of 2u-1 directly using homogeneous evaluation in c.
    cs = s.Poly(expr.as_expr().subs(b**2, x), c)
    eq = sum(cs.nth(i)*num**i*den**(cs.degree()-i) for i in range(cs.degree()+1))
    eq = s.Poly(eq, x, u, domain=s.QQ)
    assert not eq.is_zero
    while eq.rem(positive).is_zero:
        eq = eq.exquo(positive)
    if eq.as_expr().subs(x, 0) == 0:
        eq = eq.exquo(s.Poly(x, x, u, domain=s.QQ))
    return eq.primitive()[1]


# No division by v, which might be zero. H_6=A^2 is nonzero.
polys = [reduced(F.nth(7)/A),
         reduced((F.nth(5)*A**2-F.nth(6)*H.nth(5))/A),
         reduced((F.nth(4)*A**2-F.nth(6)*H.nth(4))/b),
         reduced(F.nth(6)**2-4*v**2*A**7)]
rs = [polys[0].resultant(g) for g in polys[1:]]
test = reduce(s.gcd, rs)
print("Cubic coefficient constraints", [f.degree_list() for f in polys])
print("Resultant degrees", [f.degree() for f in rs], "common factor", s.factor(test.as_expr()))
print("Rational u candidates", test.ground_roots())
assert set(test.ground_roots()) == {-1, 0, s.Rational(1, 2)}
# u=0 gives w=0 and P(0)=0. In the maximal case this is
# impossible since J*R(G)=T and J*P(G)=P*t^2*U^2 are coprime.
last = reduce(s.gcd, [s.Poly(g.as_expr().subs(u, -1), x) for g in polys])
print("u=-1, simultaneous constraints in x", s.factor(last.as_expr()))
print("remaining rational x", last.ground_roots())
assert last.degree() == 0 and not last.is_zero
