"""Exact checks of the finite layer and exponent calculations in COUNTING.md."""
from fractions import Fraction as Q
from itertools import combinations

x = Q(72171, 28661)
g = Q(2,3)
blocks = [7,8,9]
A = [(6,{3}), (3,{4,5})] + [(1,{4,6,i}) for i in blocks] + [
    (1,{5,6,i,j}) for i,j in combinations(blocks,2)]
B = [(8,set())] + [(4,{i}) for i in blocks]
rows = [(w,I|{2}) for w,I in A] + [(w,I|{1,2}) for w,I in B]
w = [9,12,23,14,14,14,14,12,12,12]
u = [x*g**min(i,7)-int(i<3) for i in range(10)]
assert sum(a for a,J in rows)==35 and sum(a for a,J in rows if 1 in J)==20
assert sum(a*b for a,b in zip(w,u)) == 55
max_cost = max(sum(u[i] for i in J) for a,J in rows)
assert max_cost<1
print('Inert prime cutoff', x, float(x), 'and excess over 7/3', x-Q(7,3))
print('Maximum disclosed geometric capacity at the cutoff', max_cost)
print('Rows', len(rows), 'total weight', sum(a for a,J in rows))
tot = 0
for m in range(1,1<<10):
    support = {i for i in range(10) if (m>>i)&1}
    multiple = len(support)==1
    if multiple and min(support)<7:
        continue
    left = sum(a*(int(bool(support & (J|{0})))-2*int(0 in support and support<=(J|{0}))) for a,J in rows)
    right = sum(w[i] for i in support)*(1+multiple)
    assert left <= right, (support,left,right)
    tot += 1
print('Layer support masks checked',tot)

# The surface proof and its finite margins, as exact rationals.
wA,wY=Q('1.0201'),Q('1.005')
det_deg=Q('0.4642')
const=8*(2/wA+1/wY)/Q('5.09')
assert const>Q('4.645') and const*det_deg**2>1
for z1000 in range(975,1539):
    z=Q(z1000,1000)
    e=Q('5.09')-2*z
    assert e>=Q('2.014') and (2/wA+1/wY)*(1/z+2/e)>=const
    assert Q('5.02')-2*z>3+2*wY-2*(z-Q('0.001'))
assert Q(8,3*131)<Q('0.025')
last=Q('0.015')+max(det_deg+wA*Q('0.5001'),2*det_deg+wA*Q('0.025'))
assert last<Q('0.9894')
assert Q(1,3)*Q('0.99')==Q(33,100)
assert 1-Q(33,100)-Q(1,10000)>Q(2,3)
assert 3-2*Q('0.99')<wA
assert wY-Q('0.99')==Q('0.015')
assert 3-2*Q('1.538')==-Q('0.076')
assert Q('0.015')+Q('0.03')+Q('1.02')-Q('0.076')==Q('0.989')
print('Weighted monomial coefficient lower bound',const,'and final large-Y exponent',last)

from itertools import combinations_with_replacement
from math import gcd, isqrt

def peel(t,B):
    u=t
    while (d:=gcd(u,B))>1:
        u//=d
    return t//u,u

def triple(n,m,l,r):
    ab=r+Q(1,n*n)+Q(1,m*m)+Q(1,l*l)
    a,b=ab.as_integer_ratio()
    B=b*r.denominator
    s2,t2=peel(n,B)
    s1,t1=peel(m,B)
    s0,t0=peel(l,B)
    c=gcd(t2,t1,t0)
    X=gcd(t2,t1)//c
    Y=gcd(t2,t0)//c
    Z=gcd(t1,t0)//c
    assert (n,m,l)==(s2*c*X*Y,s1*c*X*Z,s0*c*Y*Z)
    assert gcd(X,Y)==gcd(Y,Z)==gcd(X,Z)==1
    assert (s1**2*Z**2+s2**2*Y**2)%X**2==0
    assert (s0**2*Z**2+s2**2*X**2)%Y**2==0
    assert (s0**2*Y**2+s1**2*X**2)%Z**2==0
    shift=b*r
    floor=shift.numerator//shift.denominator
    D=(a-floor-(shift-floor))*n**2-b
    assert D>0 and D*Z**2==Q(b*s2**2,s1**2)*Y**2+Q(b*s2**2*X**2,s0**2)
    if Y>1:
        v=(Z*pow(X,-1,Y**2))%Y**2
        N=max(1,isqrt((Y**2*X)//Z))
        u,d=min((((d*v+Y**2//2)%Y**2-Y**2//2,d) for d in range(1,N+1)),key=lambda z:abs(z[0]))
        assert abs(u)*N<=Y**2
        k,rem=divmod(d*Z-u*X,Y**2)
        assert rem==0 and (u or k)
        assert (s0**2*u**2+s1**2*k**2*Y**2)%Z==0
    return Y>1 and Z>1

samples=both=0
for n,m,l in combinations_with_replacement(range(1,55),3):
    for r in [Q(0,1),Q(7,90)]:
        both+=triple(n,m,l,r)
        samples+=1
print('Shifted and unshifted triples through root 54',samples)
extra=0
for n,m,l in [(5,481,715),(130,1785,15691)]:
    for k in [1,2,3,7,11,19,23,29]:
        for r in [Q(0,1),Q(1,36)]:
            extra+=triple(n*k,m*k,l*k,r)
assert extra==32
print('Additional scaled triples with Y,Z both nontrivial',extra)
