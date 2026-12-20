"""Symbolically check the Pell unit identity and both differential formulas in power.md."""
import sympy as sy

p,u,V,U=sy.symbols("p u V U")
dp,du,P=sy.symbols("dp du P")
y=sy.Symbol("y")
W=p**2+4*u**2
dW=2*p*dp+8*u*du
S=U+p*V
v=S*p+2*V*u**2
Z=S*u**2+p*v  # z squared
T=p*Z+2*u**2*v


def check(expr):
    assert sy.expand(expr)==0


def pell(expr):
    assert sy.rem(sy.expand(expr), U**2-1-W*V**2,U)==0


pell(S**2-1-2*V*v)
pell(v*v+u*u-S*Z)
pell(T*T+4*u**6-W*Z**2)
check(T+Z*y-sy.rem((p+y)**3*(U+V*y)/4,y**2-W,y))
print("Pell and norm identities checked as polynomial remainders.")

# Differentiate U^2-WV^2=1 with U'=V P, so W V'=U P-V W'/2.
def WD(f):
    return (W*(dp*f.diff(p)+du*f.diff(u)+V*P*f.diff(U))
            +(U*P-V*dW/2)*f.diff(V))


H=u*P+3*(u*dp-p*du)
check(u*WD(T)-3*W*T*du-W*Z*H)
check(u*WD(Z)-3*W*Z*du+u*Z*dW/2-T*H)
print("Both components of the logarithmic derivative identity checked exactly.")
