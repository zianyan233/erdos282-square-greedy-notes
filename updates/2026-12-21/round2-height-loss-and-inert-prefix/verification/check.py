"""Independent integer and polynomial checks for the two proposed constructions."""
from math import isqrt
from sympy import Matrix, Poly, cancel, fraction, gcdex, primerange, symbols
from flint import fmpz


def census():
    events = []
    count = 0
    for p in primerange(31, 5_000_000):
        if p % 4 != 3:
            continue
        count += 1
        a = m = p
        for i in range(9):
            s = m*m
            n = isqrt(s//a) + 1
            assert (n-1)**2*a < s < n*n*a
            if n % p == 0:
                events.append((p, i, n//p % p))
            a, m = a*n*n-s, m*n
    assert [(p, i) for p, i, _ in events] == [(1483, 6), (700811, 7)]
    print(f'Inert primes [31,5000000): {count}, strict times 0..8. Zero boundaries.')
    print('All multiples (prime, time, unit mod p):', events)


def det_mod(rows, q):
    det = 1
    for k in range(len(rows)):
        pivot = next((j for j in range(k, len(rows)) if rows[j][k] % q), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[pivot], rows[k] = rows[k], rows[pivot]
            det = -det
        v = rows[k][k]
        det = det*v % q
        for j in range(k+1, len(rows)):
            s = rows[j][k]*pow(v, -1, q) % q
            rows[j] = [(r-s*b) % q for r, b in zip(rows[j], rows[k])]
    return det


def model_filter():
    # For each h and proposed bidegree (a,b), both outputs at starts h*i
    # would obey an implicit relation of degree <= b in the first, <= a
    # in the second coordinate. Test every monomial in that box.
    q = 1_000_000_007
    tests = [(2, 2, 4), (3, 2, 3), (4, 1, 3)]
    print('First two outputs. Determinants modulo', q, 'for (h,a,b)', tests)
    for p in primerange(31, 180):
        if p % 4 != 3:
            continue
        a = m = fmpz(p)
        roots, multiples = [], []
        for i in range(35):
            s = m*m
            n = (s//a).isqrt()+1
            assert (n-1)**2*a < s < n*n*a
            if n % p == 0:
                multiples.append(i)
            roots.append(int(n % q))
            a, m = a*n*n-s, m*n
        dets = []
        for h, left, right in tests:
            size = (left+1)*(right+1)
            rows = [[pow(roots[h*i], u, q)*pow(roots[h*i+1], v, q) % q
                     for u in range(right+1) for v in range(left+1)]
                    for i in range(size)]
            dets.append(det_mod(rows, q))
        assert all(dets) and len(multiples) <= 1
        print(f'p={p:3} times={str(multiples):6} determinants={dets}')
    print('No boundary through index 34 on these 17 seeds.')


def block_test():
    # Parameter chosen to leave the halving branch inside the window.
    t = symbols('t')
    roots = [18*t, 18*t**2-9, 36*t**4-36*t**2+5,
             216*t**6-324*t**4+63*t**2+23]
    r = 1/(324*(t*t-1))
    for n in roots:
        for d in (n*n-1/r, 1/r-(n-1)**2):
            for g in fraction(cancel(d)):
                assert all(c > 0 for c in Poly(g.subs(t,t+10), t).all_coeffs())
        r = cancel(r-1/n**2)
    num, den = map(lambda p: Poly(p, t), fraction(r))
    assert (num.degree(),den.degree()) == (10,28)
    assert num.gcd(den).degree() == 0
    assert num.gcd(num.diff()).degree() == 0
    print('All four strict cuts for every integer t >= 10. Exit degrees 10/28.')
    u, v, g = gcdex(num, den)
    d = 313186606132021803130478760000
    assert g.as_expr() == 1 and (u*num+v*den).as_expr() == 1
    for h in (u, v):
        assert all((d*c).is_Integer for c in h.all_coeffs())
    assert all(d % int(num.eval(i+10)) for i in range(500))
    assert all(c > 0 for c in Poly(num.as_expr().subs(t, t+10), t).all_coeffs())
    assert 7776*500**10 > d and num.LC() == 7776
    print(f'Integer Bezout multiplier {d}. No unit exit at step four.')
    # Check linear reconstruction first in the affine parameter and then
    # in the chart z=1/t. Use the full denominator, with no reduction.
    V = Poly(1,t)
    U = Poly(0,t)
    for n in roots:
        U, V = U*Poly(n*n,t)+V, V*Poly(n*n,t)
    d, m = V.degree(), 5
    for inverted in [False, True]:
        if inverted:
            U,V = [Poly(cancel(t**d*p.as_expr().subs(t,1/t)),t) for p in (U,V)]
        powers = range(2*m) if inverted else range(d-m+1,d+m+1)
        M = Matrix([[p.nth(i-j) if i >= j else 0
                     for p in (U,V) for j in range(m+1)] for i in powers])
        basis = M.nullspace()
        assert basis
        F = 1/(324*(t*t-1)) if not inverted else t*t/(324*(1-t*t))
        for v in basis:
            P,Q = [sum(v[i+j]*t**j for j in range(m+1)) for i in (0,m+1)]
            assert P != 0 and cancel(-Q/P-F) == 0
        print(f'Padé inverted={inverted}, matrix={M.shape}, nullity={len(basis)}, '
              'all basis elements recover the exact tail.')


if __name__ == '__main__':
    assert __debug__
    block_test()
    census()
    model_filter()
