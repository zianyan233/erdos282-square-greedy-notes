"""Rational verification of the two-pivot inert-prime count."""
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
from json import loads

X=Q(127,50)
DELTA=Q(1,1000)
threshold=1-DELTA
supports=[m for m in range(1,1024) if m.bit_count()>=2 or m>=128]
capacities=[Q(2,3)**min(i,7) for i in range(10)]


@lru_cache(None)
def lcm(marked):
    return tuple(int(bool(m & marked)) for m in supports)


@lru_cache(None)
def increment(i,marked):
    assert not (marked & (1<<i)) and i<7
    ans=[]
    for m in supports:
        if not (m & (1<<i)):
            ans.append(0)
        else:
            first=int(not (m & marked))
            last=int((m & ~(marked | (1<<i)))==0)
            ans.append(first-2*last)
    return tuple(ans)


def known_cap(marked):
    return sum(capacities[i]*X-(i<3) for i in range(10) if marked & (1<<i))


def rows_and_orders():
    fixed=[]
    for i,g in enumerate(capacities):
        co=tuple(g.denominator*a for a in lcm(1<<i))
        fixed.append((co,g.numerator*X-g.denominator*(i<3)))
    orders=[]
    direct=[]
    for earlier in range(128):
        for initial in (4,6):
            J=8*earlier+initial
            if known_cap(J)<threshold:
                direct.append(J)
                fixed.append((tuple(-a-b for a,b in zip(lcm(J),increment(0,J))),
                              -threshold-int(initial==6)))
            for u in (1,3,4,5,6):
                if not (J & (1<<u)):
                    orders.append((J,u))
    assert len(supports)==1016 and len(direct)==45 and len(orders)==640
    return fixed,orders,max(map(known_cap,direct))


fixed,orders,max_direct=rows_and_orders()


@lru_cache(None)
def row(index):
    if index<len(fixed):
        return fixed[index]
    which,choice=divmod(index-len(fixed),4)
    J,u=orders[which]
    prior=J|(1<<u)
    paid_u=int(bool(choice&1))
    paid_zero=int(bool(choice&2))
    co=tuple(-a-paid_u*b-paid_zero*c for a,b,c in
             zip(lcm(J),increment(u,J),increment(0,prior)))
    return co,-threshold-paid_zero*int(bool(prior & 2))


def visit(node,allowed):
    if isinstance(node,list):
        index,*children=node
        assert type(index) is int and 1<=index<=len(orders) and len(children)==4
        stats=[visit(child,allowed|{len(fixed)+4*(index-1)+j})
               for j,child in enumerate(children)]
        return (sum(n for n,_,_ in stats),1+max(d for _,d,_ in stats),
                min(m for _,_,m in stats))
    assert set(node)=={'cert'}
    left=[0]*len(supports)
    right=Q(0)
    for i,m in node['cert']:
        assert type(i) is int and i in allowed
        assert type(m) is int and m>0
        co,bound=row(i)
        left=[a+m*b for a,b in zip(left,co)]
        right+=m*bound
    assert min(left)>=0 and right<0
    return 1,0,-right


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    tree=loads(Path(__file__).with_suffix('.json').read_text())
    n,d,margin=visit(tree,set(range(len(fixed))))
    print('Exact inert-slice certificate for X =',X,'and cost target',threshold)
    print('1016 variables, 55 fixed inequalities, 640 four-way splits')
    print('Maximum direct disclosure capacity',max_direct)
    print('Leaves',n,'max depth',d,'smallest unnormalized contradiction',margin)
