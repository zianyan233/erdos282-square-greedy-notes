"""Exact replay of ordinary prefixes and tests at both terminal cuts."""
import csv
from pathlib import Path
from math import gcd, prod
from flint import fmpz as Z
from replay import factors, small_factors, remove

HERE = Path(__file__).resolve().parent


def run(exp, length, name):
    with (HERE/(name+'.csv')).open() as f:
        old = list(csv.DictReader(f))
    start = 6 if exp == 1 else 0
    H, A, previous = Z(1)<<((exp+1)//2), Z(2), Z(1)
    peak, rows = {}, []
    unknown = 0
    for i in range(length+1):
        assert A > 0
        odd, va = remove(A, 2)
        w2 = va-2*remove(H, 2)[1]
        unit = int(odd % 8)
        w3 = remove(A, 3)[1]-2*remove(H, 3)[1]
        debt = {p:p**e for p,(e,c) in peak.items() if p%4==3 and c==1}
        D = prod(debt.values())
        E = prod(p**e for p,(e,c) in peak.items() if p%4==3 and c==2)
        assert H%(D*E) == 0
        row = dict(i=i, root_bits=previous.bit_length() if i else 0, H_bits=H.bit_length(),
                   A_bits=A.bit_length(), v2=w2, unit=unit, v3=w3, D2_known=D,
                   D1=E, unknown=unknown, W_upper_bits=(H//D).bit_length())
        if i < len(old):
            r = old[i]
            for k,o in [('root_bits','last_bits'),('H_bits','L_bits'),('v2','v2_r'),
                        ('unit','unit2_mod8'),('v3','v3_r'),('D2_known','D2_known'),
                        ('D1','D1'),('unknown','unresolved_roots')]:
                assert row[k]==int(r[o]), (i,k,row[k],r[o])
        rows.append(row)
        if i==length:
            break
        n = max(previous+1,(H*H//A).isqrt()+1)
        g = H.gcd(n)
        u,v = H//g,n//g
        B = A*(v*v)-u*u
        assert B>0
        if i>=start:
            # n^2 A > H^2 > (n-1)^2 A certifies both rounding and no earlier hit.
            assert B*g*g < A*(2*n-1)
            assert n>previous+1
        else:
            assert n==[2,3,4,5,6,11][i]
            assert n==previous+1 or (n-1)**2*A < H*H
        fac,z = factors(n,exp,i+1)
        assert small_factors(g)[1]==1
        unknown+=int(z!=1)
        if i>=start:
            if i>start:
                assert i-1==prior['i']
                prior['old_miss_N']=int(g%carry!=0)
                prior['new_miss_N']=int(g%rise!=0)
                prior['triple_miss_N']=int(g%R!=0)
                prior['triple_cap_fail']=int(n>2*prevW*prevW+1)
                prior['triple_upper']=int(2*n>prevW*prevW+2)
            miss = [p for p,r in debt.items() if g%r]
            witness = min(miss,default=0)
            if witness:
                # b=H/g is zero mod witness. b^2+c^2 is a square for every c.
                assert u%witness==0 and witness%4==3 and A.jacobi(witness)==-1
            # All odd parts of H occurred in the prefix. An unknown
            # cofactor cannot have occurred again since g is smooth.
            carry = D//gcd(D,int(g))
            rise = prod(p**(e-peak.get(p,(0,0))[0]) for p,e in fac.items()
                        if p%4==3 and e>peak.get(p,(0,0))[0])
            assert v%rise==0
            R = carry*rise
            assert H%carry==0 and gcd(carry,rise)==1
            prior = row
            prevW = (H//carry)*(v//rise)
            W = H//D
            # Compare with W using a certified divisor of the full D.
            # The upper-range test with u applies whenever the hit's D divides g.
            up = 2*n>W*W+2
            if up:
                assert unknown==0
            row.update(g=int(g), u_bits=u.bit_length(), v_bits=v.bit_length(),
                       carry=carry, rise=rise, R=R,
                       forced_norm_fails=int((W*W+1)%(v*v)!=0) if up else '',
                       character_p=witness, misses=len(miss),
                       bound_fail=int(n>2*W*W+1), rigid_branch=int(2*n>W*W+2),
                       branch_if_D_dvd_g=int(2*n>u*u+2),
                       next_v2=fac.get(2,0), next_v3=fac.get(3,0),
                       raised_two=int(v%2==0), next_residual_bits=z.bit_length() if z>1 else 0)
        for p,e in fac.items():
            f,count=peak.get(p,(0,0))
            if e>f:
                peak[p]=(e,1)
            elif e==f:
                peak[p]=(f,count+1)
        if i>=start:
            nextD = prod(p**e for p,(e,c) in peak.items() if p%4==3 and c==1)
            assert nextD%R==0
        H,A,previous=H*v,B,n
        if i>=len(old)-1:
            print(name,'positive roots',i+1,'bits',n.bit_length(),'gcd',g,flush=True)
    # For a second endpoint certificate seek an inert divisor of the
    # unreduced numerator which is prime to the full denominator.
    odd_witness = next((p for p in small_factors(A)[0] if p%4==3 and H%p),0)
    print(name,'raw denominator v2',exp+2*sum(int(t.get('next_v2',0)) for t in rows)+
          (8 if exp==1 else 0),'inert numerator witness',odd_witness,flush=True)
    for field in ['character_p','bound_fail','rigid_branch','branch_if_D_dvd_g','raised_two']:
        print(name,field, [t['i'] for t in rows[start:-1] if t[field]],flush=True)
    for field in ['old_miss_N','new_miss_N','triple_miss_N','triple_cap_fail','triple_upper']:
        print(name,field,sum(t[field] for t in rows[start:-2]),'of',length-start-1)
    print(name,'end cut',length,'v2',w2,'unit',unit,'v3',w3,
          'D1',E,'D2 divisor bits',D.bit_length(),'unknown',unknown,flush=True)
    return rows, start


if __name__=='__main__':
    assert __debug__
    for power,m,label in [(1,49,'half'),(87,39,'power87')]:
        rows, start=run(power,m,label)
        with (HERE/(label+'_burn.csv')).open('w') as file:
            w=csv.DictWriter(file,fieldnames=rows[start].keys(),lineterminator='\n')
            w.writeheader()
            w.writerows(rows)

