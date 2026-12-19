"""Small exact regression tests for the order score in GLOBAL.md.

This maximizes over orders and pairs by dynamic programming. It does not
use the grouping or bin construction from the general proof.
"""
from functools import cache
from itertools import combinations, product
from random import Random


def scores(n, weights):
    w = [[0]*n for _ in range(n)]
    for (i,j),a in zip(combinations(range(n),2),weights,strict=True):
        w[i][j] = w[j][i] = a
    d = [sum(row) for row in w]
    single = all(2*w[i][j]<=max(d[i],d[j]) for i,j in combinations(range(n),2))

    @cache
    def best(vertices):
        if not vertices:
            return 0
        answer = 0
        for i in vertices:
            residual = vertices - {i}
            out = sum(w[i][j] for j in residual)
            answer = max(answer, min(out,d[i]-out) + best(residual))
            if not single:
                for j in residual:
                    if j > i and w[i][j]:
                        answer = max(answer,w[i][j]+best(residual-{j}))
        return answer

    return single,best(frozenset(range(n)))


def test(n, cases):
    checked = balanced = 0
    for weights in cases:
        single, gain = scores(n, weights)
        assert 3*gain>=sum(weights), (n,weights,gain,single)
        checked += 1
        balanced += int(single)
    print(f'Vertices {n}, checked {checked}, single-vertex cases {balanced}')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions to run the checks.')
    assert scores(3,(1,1,1))==(True,1)
    for n,k in [(3,10),(4,4),(5,3),(6,2)]:
        test(n, product(range(k),repeat=n*(n-1)//2))
    rng = Random(282)
    for n in [7,8,9]:
        test(n, (tuple(rng.randrange(11)**3 for _ in range(n*(n-1)//2))
                 for _ in range(100)))
