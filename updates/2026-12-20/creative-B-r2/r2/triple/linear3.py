"""Rational arithmetic certificates for Section 8, no numerical root tests."""
import sympy as sp

A,B,C,D,E,X=sp.symbols("A B C D E X")
z=A*X**4+B*X**3+C*X**2+D*X+1
F=sp.Poly(z**3,X)
T=sp.expand(E*X**3+sum(3*F.nth(h)/(3-h)*X**h for h in range(13) if h!=3))
# The X^3 equation F.nth(3)=0 is unnecessary for ruling out j=3.
p=sp.div(-T,z**2,X)[0]
eq0=56*A**3+147*A**2*B*D+96*A**2*C**2-69*A*B**2*C+10*B**4
eq1=56*A**2*D-6*A*B*C+B**3
eq7=546*A**3*B+780*A**3*C*D-228*A**2*B**2*D-219*A**2*B*C**2+116*A*B**3*C-15*B**5
assert sp.cancel((p.coeff(X,0)-1)*420*A**3-eq0)==0
assert sp.cancel((p.coeff(X,1)-5*D/2)*(-168*A**2/5)-eq1)==0
assert sp.cancel(sp.expand(T+p*z**2).coeff(X,7)*(-840*A**2)-eq7)==0
print("j=3 coefficient identities passed")
sub={D:B*(6*A*C-B**2)/(56*A**2)}
f=8*eq0.subs(sub)
g=(39*B*eq0-4*eq7).subs(sub)*sp.Rational(56,5)
assert sp.cancel(f-(448*A**3+768*A**2*C**2-426*A*B**2*C+59*B**4))==0
assert sp.cancel(g-B*(48000*A**2*C**2-26738*A*B**2*C+3711*B**4))==0
print("j=3 elimination passed")
for y in [sp.Rational(4,15),sp.Rational(29,100)]:
    v=768*y**2-426*y+59
    w=48000*y**2-26738*y+3711
    assert v>0 and w<0
    print("endpoint, f, g",y,v,w)
assert sp.Rational(4,15)<sp.Rational(426,1536)<sp.Rational(29,100)
z=1+A*X**2
T=1+9*A*X**2+E*X**3-9*A**2*X**4-A**3*X**6
assert sp.expand(3*T-X*sp.diff(T,X)-3*z**3)==0
q=sp.expand(T**2+4*X**6-((1+A*X**2)**2+4*X**2)*z**4)
assert q.coeff(X,2)==12*A-4 and q.coeff(X,3)==2*E
assert q.subs({A:sp.Rational(1,3),E:0}).expand().coeff(X,6)!=0
print("j=1 coefficient identities passed")
