"""Replay the superquadratic count's linear inequalities over the rationals.

No optimization package is used. A leaf combines admissible inequalities
with nonnegative integer coefficients to produce a contradiction.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
from json import loads


class Form(dict):
    """Sparse linear form on named variables."""
    def __add__(self, other):
        out = Form(self)
        for key, x in other.items():
            out[key] = out.get(key, 0) + x
        return out

    def __rmul__(self, scale):
        return Form({key: scale*x for key, x in self.items()})

    def __sub__(self, other):
        return self + (-1)*other


def unit(key):
    return Form({key: 1})


def total(forms):
    return sum(forms, Form())


# Vertex 5 denotes the whole tail. An edge is a tuple of actual marks, so
# it can use 5 twice or three times. Other repeated marks are excluded.
def choices(size):
    for seq in combinations_with_replacement(range(1,6), size):
        if len([i for i in seq if i!=5]) == len(set(seq)-{5}):
            yield seq


at_zero_pair = [(0,)+p for p in choices(1)]
at_zero_triple = [(0,)+p for p in choices(2)]
pairs = at_zero_pair + list(choices(2))
edges = at_zero_pair + at_zero_triple + list(choices(2)) + list(choices(3))
at_zero = at_zero_pair + at_zero_triple
assert len(edges) == len(set(edges))


def weight(e):
    return unit(('weight',e))


def charged(e):
    assert e in at_zero
    return unit(('charged',e))


def pair_sum(vertices):
    return total(weight(e) for e in pairs if set(e)<=vertices)


def incoming(v, before):
    terms = []
    for e in edges:
        if v in e and set(e)-{v}<=before:
            terms.append(2*weight(e)-charged(e) if 0 in e else weight(e))
    return total(terms)


def outgoing(v, after):
    return total(weight(e) for e in edges if v in e and set(e)-{v}<=after)


X = Q(203,100)
TARGET = 2-Q(1,10000)
all_vertices = set(range(6))
V = unit(('other',()))
baseline = total(weight(e) for e in edges) + V
rows = []


def le(form, bound):
    rows.append((form, bound))


# Fixed inequalities in the order documented in SUPERQUADRATIC.md.
le(total(charged(e) for e in at_zero), 1)
le(total(len(e)*weight(e) for e in edges) + 4*V, 3*X)
le(pair_sum(all_vertices)-3*baseline, -3*TARGET)
le(total(weight(e) for e in at_zero), X)
for i in range(1,6):
    budget = Q(2,3)**i * (3 if i==5 else 1)
    le(budget.denominator * total(e.count(i)*weight(e) for e in edges),
       budget.numerator * X)
for e in at_zero:
    le(charged(e)-weight(e), 0)
for e in at_zero_pair:
    if 5 not in e:
        le(weight(e)-baseline, -TARGET)
for e in edges:
    if 5 not in e:
        le(3*weight(e) + pair_sum(all_vertices-set(e)) - 3*baseline, -3*TARGET)
assert len(rows)==49

# Each split gives four alternative inequalities, at least one of which
# holds if the order earns too little.
splits = []
for other in range(1,5):
    rest = sorted(all_vertices-{0,other})
    for mask in range(1,15):
        before = {v for j,v in enumerate(rest) if (mask>>j)&1}
        after = set(rest)-before
        internal = pair_sum(before)+pair_sum(after)
        for u,h in [(0,other),(other,0)]:
            splits.append((before,u,h,after))
            for x in [incoming(u,before),outgoing(u,after|{h})]:
                for y in [incoming(h,before|{u}),outgoing(h,after)]:
                    le(internal+3*(x+y)-3*baseline, -3*TARGET)
assert len(rows)==497 and len(splits)==112
assert len(baseline)+len(at_zero)==59


def visit(node, allowed):
    if isinstance(node, list):
        index,*children = node
        assert type(index) is int and 1<=index<=len(splits)
        assert len(children)==4
        stats = [visit(child, allowed|{49+4*(index-1)+j})
                 for j,child in enumerate(children)]
        return (sum(n for n,_,_ in stats), 1+max(d for _,d,_ in stats),
                min(m for _,_,m in stats))
    assert set(node)=={'cert'}
    left = Form()
    right = Q(0)
    for i,m in node['cert']:
        assert type(i) is int and i in allowed
        assert type(m) is int and m>0
        form,bound = rows[i]
        left = left + m*form
        right += m*bound
    assert min(left.values())>=0 and right<0
    return 1,0,-right


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    tree = loads(Path(__file__).with_suffix('.json').read_text())
    n,d,margin = visit(tree,set(range(49)))
    print('Exact superquadratic certificate for X =',X,'and base cost target',TARGET)
    print('59 nonnegative variables, 49 fixed inequalities, 112 four-way splits')
    print('Leaves',n,'max depth',d,'smallest unnormalized contradiction',margin)
