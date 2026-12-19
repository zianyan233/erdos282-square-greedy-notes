"""Layer proof and exact endpoint for the positive-proportion estimate."""

from fractions import Fraction as Q

def layer(m):
    def k(j):
        return int(bool(m & (1 | j))) - 2*int(bool(m & 1) and not (m & ~(1 | j)))
    c12 = int(bool(m & 6)) - 2*(m == 6)
    lhs = 2*k(2) + k(4+8) + k(4+16) + 2*c12
    rhs = 4*int(bool(m & 2)) + 2*(m & (4+8+16)).bit_count()
    return lhs, rhs

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep Python assertions enabled.')
    masks = [m for m in range(32) if m.bit_count() >= 2]
    for m in masks:
        a,b = layer(m)
        assert a <= b
    x = Q(729,256)
    u1,u2,u3,u4 = Q(2,3)*x-1,Q(4,9)*x-1,Q(9,16),Q(3,8)
    assert Q(32,243)*x == u4
    assert 4*u1+2*u2+2*u3+2*u4 == 6
    assert max(u1,u2,u2+u3,u2+u4,u3+u4) < 1
    print(len(masks),'five-root layers checked. Both critical equalities at',x)
