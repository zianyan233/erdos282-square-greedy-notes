"""Five-root joint-digit certificate, with caps for X=3.01."""

from fractions import Fraction as Q
from pathlib import Path
import json

X = Q(301,100)
T = Q(993,1000)
caps = (X-1,2*X/3-1,4*X/9-1,Q(595,1000),Q(3966,10000))
supports = tuple(m for m in range(1,32) if m.bit_count() >= 2)

def lcm(k):
    return tuple(int(bool(m & k)) for m in supports)

def pivot(i,k):
    assert 0 <= i < 5 and k & (1 << i) == 0
    return tuple(int(not (m & k))-2*int(m & ~(k | (1 << i)) == 0)
                 if m & (1 << i) else 0 for m in supports)

def cap(k):
    return sum(c for i,c in enumerate(caps) if k & (1 << i))

fixed = [(lcm(1 << i),c) for i,c in enumerate(caps)]
direct = [k for k in range(2,32,2) if k & 6 and cap(k) < T]
for k in direct:
    fixed.append((tuple(-a-b for a,b in zip(lcm(k),pivot(0,k))),-T-int(k & 6 == 6)))
# For a fixed proper nonempty intersection with the three special roots,
# omit the product of all layers having that intersection.
for h in range(2,7):
    fixed.append((tuple(-int(bool(m & 7))+int(m & 7 == h) for m in supports),-T))

orders = [(4,(3,0)),(20,(3,0)),(4,(1,0)),(24,(0,1)),
          (4,(4,0)),(8,(1,0)),(8,(0,1))]
rows = list(fixed)
ranges = []
for k0,steps in orders:
    ranges.append(range(len(rows),len(rows)+4))
    for mask in range(4):
        k = k0
        a = tuple(-v for v in lcm(k))
        b = -T
        for j,i in enumerate(steps):
            if mask & (1 << j):
                a = tuple(u-v for u,v in zip(a,pivot(i,k)))
                b -= int(i == 0 and k & 6 == 6)
            k |= 1 << i
        assert k & 1 and k & 6
        rows.append((a,b))

def row(i):
    return rows[i]

def visit(node,allowed):
    if isinstance(node,list):
        j,*children = node
        assert type(j) is int and 0 <= j < len(orders)
        assert len(children) == len(ranges[j]) == 4
        tests = [visit(child,allowed | {i}) for child,i in zip(children,ranges[j])]
        return sum(t[0] for t in tests),1+max(t[1] for t in tests),min(t[2] for t in tests)
    assert set(node) == {'cert'}
    lhs = [0]*len(supports)
    rhs = Q(0)
    for idx,n in node['cert']:
        assert type(idx) is int and idx in allowed and type(n) is int and n > 0
        a,b = row(idx)
        lhs = [s+n*c for s,c in zip(lhs,a)]
        rhs += n*b
    assert min(lhs) >= 0 and rhs < 0
    return 1,0,-rhs

def read():
    return json.loads(Path(__file__).with_suffix('.json').read_text())

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    v,theta = Q(3965,10000),Q(3,100000)
    assert 32*X/243 < v-2*theta
    assert v+theta < caps[4] and 3*v/2+3*theta < caps[3]
    assert T+2*X/3-2 < 1
    counts = visit(read(),set(range(len(fixed))))
    print('Five-root joint digit, X =',X,'target',T,'margin',1-(T+2*X/3-2))
    print(len(supports),'masks,',len(fixed),'fixed rows,',len(orders),'orders')
    print('Leaves',counts[0],'depth',counts[1],'minimum unnormalized contradiction',counts[2])
