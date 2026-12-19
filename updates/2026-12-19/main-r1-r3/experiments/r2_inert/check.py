"""Exact verification of the early-prefix inert-prime linear certificate."""

from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import json

X = Q(641, 250)
T = Q(9999, 10000)
supports = tuple(m for m in range(1, 1 << 10)
                 if m.bit_count() >= 2 and (m >> 6).bit_count() <= 1)
caps = tuple(X * Q(2,3)**min(i,7) - (i < 3) for i in range(10))
assert len(supports) == 309

@lru_cache(None)
def lcm(k):
    return tuple(int(bool(k & m)) for m in supports)

@lru_cache(None)
def pivot(i,k):
    assert 0 <= i < 7 and k & (1 << i) == 0
    return tuple(int(not (m & k)) - 2*int(m & ~(k | (1 << i)) == 0)
                 if m & (1 << i) else 0 for m in supports)

def cap(k):
    return sum(c for i,c in enumerate(caps) if k & (1 << i))

def score(i,m):
    return int(bool(m & (1 << i))) * ((m & 1) + 2*int(m == 1 + (1 << i)))

# Rows (a,b) mean a dot w <= b, where w is a nonnegative vector.
fixed = [(lcm(1 << i),c) for i,c in enumerate(caps)]
direct = [k for k in range(2, 1024, 2) if k & 6 and cap(k) < T]
for k in direct:
    fixed.append((tuple(-a-b for a,b in zip(lcm(k), pivot(0,k))),
                  -T-int(k & 6 == 6)))
for i in (7,8):
    fixed.append((tuple(score(i+1,m)-score(i,m) for m in supports), Q(0)))
orders = []
extensions = []
for k in range(0, 1024, 2):
    if k & 6:
        orders.append((k,(0,)))
    else:
        orders.extend([(k,(0,1)), (k,(0,2))])
    for i in range(1,7):
        if not k & (1 << i) and (k | (1 << i)) & 6:
            orders.append((k,(i,0)))
ranges = []
for j,(_,steps) in enumerate(orders):
    start = len(fixed) + len(extensions)
    ranges.append(range(start,start+(1 << len(steps))))
    extensions.extend((j,h) for h in range(1 << len(steps)))

@lru_cache(None)
def row(idx):
    if idx < len(fixed):
        return fixed[idx]
    j,h = extensions[idx-len(fixed)]
    k,steps = orders[j]
    a = tuple(-v for v in lcm(k))
    b = -T
    for t,i in enumerate(steps):
        if h & (1 << t):
            a = tuple(u-v for u,v in zip(a,pivot(i,k)))
            b -= int(i == 0 and k & 6 == 6)
        k |= 1 << i
    assert k & 1 and k & 6
    return a,b

def visit(node,allowed):
    if isinstance(node,list):
        j,*children = node
        assert type(j) is int and 0 <= j < len(orders)
        assert len(children) == len(ranges[j])
        tests = [visit(child, allowed | {i}) for child,i in zip(children,ranges[j])]
        return sum(t[0] for t in tests), 1+max(t[1] for t in tests), min(t[2] for t in tests)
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
    return json.loads(Path(__file__).with_name('certificate.json').read_text())

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    counts = visit(read(),set(range(len(fixed))))
    print('Inert-prime early-prefix certificate for X =',X,'and target',T)
    print(len(supports),'masks,',len(fixed),'fixed rows,',len(direct),'direct orders')
    print('Largest direct initial cost',max(map(cap,direct)))
    print('Leaves',counts[0],'depth',counts[1],'minimum unnormalized contradiction',counts[2])
