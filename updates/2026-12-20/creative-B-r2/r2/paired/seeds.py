"""Test the shared quotient on different starting denominators and history conventions."""
from flint import fmpz as Z
from math import gcd


def run(num,den,m,steps):
    assert 0<num*9<=den and gcd(num,den)==1 and (m*m)%den==0
    m=Z(m)
    A=Z(num)*m*m//den
    L=m
    counts=[0]*6
    for i in range(steps):
        n=(m*m//A).isqrt()+1
        assert A*(n-1)**2<=m*m<A*n*n
        H=m*n
        C=A*n*n-m*m
        k=(H*H//C).isqrt()
        assert C*k*k<=H*H<C*(k+1)**2
        hit=C*k*k==H*H
        assert (A*L*L)%(m*m)==0
        D=m*m//A.gcd(m*m)
        w=n*n//(n*n).gcd(D)
        z=k*k//(k*k).gcd(D)
        if hit:
            g=n.gcd(k)
            assert w==z==gcd(int(g*g),int((n//g)**2+(k//g)**2))
        for j,B in enumerate((m,L)):
            q=n//n.gcd(B)
            s=k//k.gcd(B)
            if hit:
                assert q==s and q%4==1
            counts[j]+=int(q==s)
            counts[2+j]+=int(q%4!=1 or s%4!=1)
        counts[4]+=int(w==z)
        counts[5]+=int(hit)
        A,m=C,H
        L=L*n//L.gcd(n)
    return counts


if __name__=='__main__':
    assert __debug__
    print('seed | pairs | matching quotients (product,lcm) | rejected by mod 4 (product,lcm) | equal square quotients for reduced denominator | hits')
    rows=[('2^-87',1,2**87,2**44),('2^-87 with inflated M',1,2**87,2**87),
          ('3^-55',1,3**55,3**28),('5^-39',1,5**39,5**20),
          ('2^-47*3^-29',1,2**47*3**29,2**24*3**15),
          ('7/(2^33*3^17*5^13)',7,2**33*3**17*5**13,2**17*3**9*5**7),
          ('1/(2^44-1)^2',1,(2**44-1)**2,2**44-1),
          ('1/64 (return after 2 steps)',1,64,8),
          ('1/14^2',1,14**2,14),('1/53618^2',1,53618**2,53618)]
    for name,num,den,m in rows:
        counts=run(num,den,m,18)
        print(name,18,*counts,sep=' | ')
    print('Each row concerns one finite prefix of its own strict process.')
