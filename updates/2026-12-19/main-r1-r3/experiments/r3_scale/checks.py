"""Exact local algebra checks in R3_SEPARATION.md. No height input."""
import sympy as sy

z,h,t,u=sy.symbols("z h t u")
A=sy.sqrt(2)/2
B=3*A/4
Z=A/z+B*z+h*z**2/(4*sy.sqrt(2))
W=1-1/(1+z**2)**2-1/Z**2
bracket=(z**2+2)*(4+3*z**2+h*z**3)**2-32*(1+z**2)**2
quintic=h**2*z**5+6*h*z**4+(2*h**2+9)*z**3+20*h*z**2+10*z+16*h
assert sy.expand(bracket - z**3*quintic)==0
assert sy.cancel(W-z**2*bracket/((1+z**2)**2*(4+3*z**2+h*z**3)**2))==0
assert sy.rem(4+3*z**2+h*z**3,z**2+1,z)==1-h*z
assert sy.expand(bracket.subs(h,0)-z**4*(10+9*z**2))==0
U1=sy.sqrt(sy.Rational(32,10))*(1+z**2)*(A+B*z**2)/z**3
U2=sy.sqrt(sy.Rational(32,9))*(1+z**2)*(A+B*z**2)/z**4
assert sy.cancel(W.subs(h,0)-1/U1**2-1/U2**2)==0
f=(1+u)*(1+u/2)**(-sy.Rational(1,2))
assert sy.series(f,u,0,3).removeO()==1+3*u/4-5*u**2/32
for power in (sy.Rational(1,2),-sy.Rational(1,4)):
    for shift in (0, 2):
        y=(t+shift)**power
        assert sy.simplify((t+shift)*sy.diff(y,t)-power*y)==0
print("PASS. Square-root expansion, scaled quintic, exceptional points and two-square decomposition.")
