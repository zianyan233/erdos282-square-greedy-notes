"""All two-step paths in a fixed class with bounded odd gap root.

No bound on the starting denominator or the first output is required.
The first gap is (2k+1)^2 with 1 <= k < LIMIT. The case k=0 already
forces the ratio of the first two denominators to be an integer square.
"""
from collections import Counter
from math import gcd, isqrt
from flint import fmpz

LIMIT = 25000


def square_divisors(t):
    divisors = [1]
    for p, e in fmpz(t).factor():
        powers = [int(p)**i for i in range(2*e+1)]
        divisors = [j*q for q in powers for j in divisors]
    return divisors


def path(B, bound=16):
    digits = []
    for _ in range(bound):
        n = isqrt(B)+1
        if (n-1)**2 == B:
            return digits, "hit"
        gap = n*n-B
        d = isqrt(gap)
        if d*d != gap or n*n % d:
            return digits, "exit"
        c = d//gcd(d, n)
        digits.append((n, d, c))
        new = B*n*n//gap
        assert new*gap == B*n*n and new > B
        assert (new % B != 0) == (c != 1)
        B = new
    return digits, "cutoff"


def search():
    counts = Counter()
    split = Counter()
    longest = (0, 0, [])
    for k in range(1, LIMIT):
        a = 2*k+1
        t = k*(k+1)
        # If the first gap is a^2, let L=n^2/a. Then the second root
        # is m=L-k with gap b^2=L+k^2, and b divides m^2.
        # Since m=b^2-t this is equivalent to b dividing t^2.
        for b in square_divisors(t):
            n2 = a*(b*b-k*k)
            if 4*n2 <= (a*a+1)**2:
                continue
            n = isqrt(n2)
            if n*n != n2:
                continue
            m = b*b-t
            B = n2-a*a
            digits, reason = path(B)
            assert digits[0][:2] == (n, a) and digits[1][:2] == (m, b)
            assert digits[0][2] > 1 or digits[1][2] > 1
            counts[len(digits), reason] += 1
            split[digits[0][2] > 1, digits[1][2] > 1] += 1
            if len(digits) > longest[0]:
                longest = len(digits), B, digits
    print("Odd gaps", LIMIT, "by length and exit", sorted(counts.items()))
    print("Steps with nonintegral ratio roots", sorted(split.items()))
    depth, B, path_data = longest
    summary = [(n.bit_length(), d, c) for n, d, c in path_data]
    print("Longest (length, B, (root bits, gap root, ratio denominator))", depth, B, summary)
    assert counts and all(reason == "exit" for _, reason in counts)


if __name__ == "__main__":
    assert __debug__
    search()
