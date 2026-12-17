"""Exact search and certificate for a five-root block. Run with Python + SymPy."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import re
from math import isqrt
from sympy import Poly, symbols, Matrix, ZZ

u,v = symbols("u v")
def poly(f):
    return Poly(f,u,v,domain=ZZ)
def less_than_zero(a,b):
    # Exact sign of a + b*(1+sqrt(5))/2.
    t=2*a+b
    if b >= 0:
        return t < 0 and t*t > 5*b*b
    return t <= 0 or t*t < 5*b*b

E = 1+u*v
F = E+u*v**2
G = E*F+u**2*v**3
den = (poly(E)*poly(F)*poly(G))**2
num = poly(u**2+v**2)*den
for term, divisor in [(u**2*v**2,E), (u**2*v**4,F), (u**4*v**6,G)]:
    num += poly(term)*den.exquo(poly(divisor)**2)
# Seek H=A+Bz. Kill everything of weight below 6+8 phi after multiplication.
basis = list(product(range(2),range(6),range(6)))
rows = {}
for k,(b,i,j) in enumerate(basis):
    for (r,s),t in (num if b else den).terms():
        if less_than_zero(r+i-6,s+j-8):
            rows.setdefault((r+i,s+j),[0]*len(basis))[k] = int(t)
kernel = Matrix(list(rows.values())).nullspace()
assert len(kernel)==1
vec = kernel[0]*38/kernel[0][basis.index((1,0,0))]
assert all(z.is_Integer for z in vec)
A,B = [poly(sum(z*u**i*v**j for z,(b,i,j) in zip(vec,basis) if b==which)) for which in (0,1)]
def table(p):
    return [[int(p.nth(i,j)) for j in range(6)] for i in range(6)]
print("Padé matrix rows,columns,nullity =",len(rows),len(basis),len(kernel))
print("A, rows in u, columns in v =",table(A))
print("B, rows in u, columns in v =",table(B))
# Compare the certificate against both arrays displayed in PADE.md.
arrays=re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}",(Path(__file__).resolve().parent.parent/"PADE.md").read_text(),re.S)
assert len(arrays)==2 and (len(rows),len(basis))==(89,72)
for C,block in zip((A,B),arrays):
    assert table(C)==[[int(x) for x in line.split("&")] for line in block.strip().split(r"\\")]
P = den*A+num*B
lower = {(i,j):int(t) for (i,j),t in P.terms()
         if all(a>i or b>j or (a,b)==(i,j) for a,b in P.monoms())}
print("coordinatewise minimal terms =",lower)
assert lower == {(6,8):-92,(9,7):-5,(5,9):1}
AB = sum(abs(int(t)) for t in B.coeffs())
rest = sum(abs(int(t)) for t in P.coeffs())-98
print("l1 norms B, residual excluding minimal terms =",AB,rest)
assert rest==30069 and AB==627
# For x>=10^12, u=1/x, v<=2u^(3/2). Test the crude constants in the proof.
U=Fraction(1,10**7)
assert (1+U**2)**2 * (1+U**2+U**3)**2 * ((1+U**2)*(1+U**2+U**3)+U**5)**2 < 2
assert rest*U < 1 and 1764*4*AB*U < 1

def evaluate(f,a,b):
    return sum(int(k)*a**i*b**j for (i,j),k in f.terms())

for x in (10**7,10**12,10**13+39, 2**120+1):
    for y in (isqrt((x**3-1)//4)+1, x*x, x**3):
        digits=[x,y]
        for _ in range(3):
            digits.append(digits[-2]*digits[-1]+1)
        h=digits[-1]
        a,b=Fraction(1,x),Fraction(1,y)
        t=(a**6*b**8+a**9*b**7)
        for extra in (0,Fraction(4,h**3)):
            rem=sum(Fraction(1,n*n) for n in digits)+extra
            val=evaluate(A,a,b)+evaluate(B,a,b)*rem
            assert -100*t <= val < 0
            assert rem.denominator*x**5*y**5*val % 1==0
            assert rem.denominator*200 >= min(x*y**3,x**4*y*y)
print("24 rational evaluations, including both ends of the tail error interval, passed")
