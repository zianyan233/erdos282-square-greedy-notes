"""Exact, dependency-free replay of the balanced two-prime certificate."""
from fractions import Fraction as F
from functools import lru_cache
from json import loads
from pathlib import Path

X = F(12, 5)
B = F(999, 1000)
HALF = F(1, 2)
SUPPORTS = tuple(m for m in range(1, 1024)
                 if m.bit_count() >= 2 and (m >> 5).bit_count() <= 1)


@lru_cache(None)
def hit(s):
    return tuple(int(bool(s & m)) for m in SUPPORTS)


@lru_cache(None)
def increment(i, s):
    assert 0 <= i < 7 and not (s >> i & 1)
    t = s | 1 << i
    return tuple(int(not (m & s)) - 2*int(m & ~t == 0)
                 if m >> i & 1 else 0 for m in SUPPORTS)


def verify(case, data):
    def gain(s):
        return HALF * sum(1 for m in (7, case) if m & ~s == 0)

    caps = [X * F(2, 3)**min(i, 7)
            - HALF * sum((m >> i) & 1 for m in (7, case))
            for i in range(10)]
    assert min(caps) >= 0

    @lru_cache(None)
    def alternatives(s, order):
        assert 0 <= s < 1024 and 1 <= len(order) <= 3
        initial_cap = sum(x for i, x in enumerate(caps) if s >> i & 1)
        t = s
        steps = []
        for i in order:
            d = increment(i, t)
            prev = t
            t |= 1 << i
            steps.append((i, d, gain(t) - gain(prev)))
        target = gain(t) - (1 - B)
        assert target > 0
        result = {}
        for bits in range(1 << len(order)):
            chosen = [a for j, a in enumerate(steps) if bits >> j & 1]
            mx = initial_cap + sum(caps[i]-g for i, d, g in chosen)
            if mx < target:
                continue
            co = tuple(-sum(a) for a in zip(hit(s), *(d for i, d, g in chosen)))
            rhs = -target - sum(g for i, d, g in chosen)
            result[bits] = (co, rhs)
        return result

    if case == 14:
        # Disclose 2,3 and pivot at 1 to recover the prime on 123.
        assert not alternatives(12, (1,))
        return 1, 0

    rows = []
    fixed = set()
    for j, entry in enumerate(data['rows']):
        kind, *args = entry
        if kind == 'c':
            i, = args
            assert 0 <= i < 10
            row = hit(1 << i), caps[i]
            fixed.add(j)
        elif kind == 'd':
            s, blocks = args
            assert 0 < s < 16 and gain(s) > 0
            left = s
            for m in blocks:
                assert m in SUPPORTS and m & ~left == 0
                left ^= m
            row = (tuple(-v + int(m in blocks) for v, m in zip(hit(s), SUPPORTS)),
                   -gain(s) + (1-B))
            fixed.add(j)
        else:
            assert kind == 'p'
            s, order, bits = args
            options = alternatives(s, tuple(order))
            row = options[bits]
            if len(options) == 1:
                fixed.add(j)
        rows.append(row)

    def visit(tree, active):
        if isinstance(tree, list):
            path, *children = tree
            assert len(path) == len(children) and path
            tag, s, order, _ = data['rows'][path[0]]
            assert tag == 'p'
            options = alternatives(s, tuple(order))
            assert [data['rows'][i] for i in path] == [
                ['p', s, order, bits] for bits in options]
            stats = [visit(node, active | {i}) for node, i in zip(children, path)]
            return sum(a for a,b in stats), 1+max(b for a,b in stats)
        assert set(tree) == {'cert'}
        left = [0]*len(SUPPORTS)
        right = F(0)
        for j, multiplier in tree['cert']:
            assert type(j) is int and j in active
            assert type(multiplier) is int and multiplier > 0
            co, rhs = rows[j]
            left = [a + multiplier*b for a,b in zip(left, co)]
            right += multiplier*rhs
        assert min(left) >= 0 and right < 0
        return 1, 0

    return visit(data['tree'], fixed)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    data = loads(Path(__file__).with_name('balanced.json').read_text())
    print('Balanced inert products, x =', X, 'target =', B,
          'layer variables =', len(SUPPORTS))
    for case in (7, 11, 13, 14, 15):
        n, d = verify(case, data.get(str(case)))
        print('mask', case, 'verified, leaves', n, 'maximum depth', d)
