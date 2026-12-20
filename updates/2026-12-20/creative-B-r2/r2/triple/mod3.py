from flint import nmod_poly
from flint.utils.flint_exceptions import DomainError
from itertools import product
X=nmod_poly([0,1],3)
def polys(d, exact=False):
  for cs in product(range(3), repeat=d+1):
    if exact and not cs[-1]: continue
    yield nmod_poly(list(cs),3)
for h in range(1,4):
  d=2*h; y=0
  for M in polys(h,True):
    if M[h]!=1:continue
    for D in polys(h):
      K=D-M*M
      if K.derivative()==0:continue
      P=K*(K-1)
      Z2=-K*K-(K+1)*D**3
      if Z2.degree()*2>5*d: continue
      try: Z=Z2.sqrt()
      except DomainError: continue
      if Z==0 or M**3*P%Z!=0:continue
      print(h,M,D,K,Z,(M**3*P)//Z,flush=True);y+=1
  print('done',h,y,flush=True)
