"""Finite checks for the reset argument. Python integers, no floating estimates."""
from math import gcd, isqrt


def three(k):
    s = 2*k+1
    w = k*(k+1)
    a = isqrt(w*w//s)+1
    p = s*a*a-w*w
    assert p > 0 and (16*p+1) % s == 0
    assert (4*a)**2 == s**3 - 2*s + (16*p+1)//s
    y = isqrt(p)
    if y*y != p or a*w % y != 0:
        return None
    b = a*w//y
    g = gcd(a,b)
    u, v = a//g, b//g
    assert w % (u*v) == 0 and g % (w//(u*v)) == 0
    z = g//(w//(u*v))
    assert u*u+v*v == s*z*z
    assert w*w*(a*a+b*b) == s*a*a*b*b
    assert gcd(u,v*z) == gcd(v,z) == 1
    assert (s*u*u-z*z) % v == 0
    assert (z**4-u**4) % v == 0
    v1 = (z**4-u**4)//v
    assert (v1*v1+u**6) % (z*z) == 0
    e = (v1*v1+u**6)//(z*z)
    if v1 != 0:
        assert (e*e-u**8) % v1 == 0 and e != u**4
    if s >= 10000:
        assert 2*u <= z and v1 > 0
        assert s**3 <= (2*5**8)**2 * z**10
    return a,b,u,v,z,v1,e


def exercise_identities():
    count = 0
    for z in range(2,300):
        for u in range(1,z):
            if gcd(u,z) != 1:
                continue
            # v² + u² ≡ 0 mod z². Test both subsequent divisibilities.
            t = z**4-u**4
            for v in range(1,80):
                if t % v or (v*v+u*u) % (z*z):
                    continue
                v1 = t//v
                assert (v1*v1+u**6) % (z*z) == 0
                e = (v1*v1+u**6)//(z*z)
                assert (e*e-u**8) % v1 == 0 and e != u**4
                count += 1
    print('Extra primitive triples',count)


if __name__ == '__main__':
    assert __debug__
    exercise_identities()
    count = 0
    print('k, (a,b,u,v,z,v1,e)')
    for k in range(4,20000001,2):
        out = three(k)
        if out:
            print(k,out,flush=True)
            count += 1
    print('Three-step returns found for even k from 4 to 20000000 inclusive',count)
