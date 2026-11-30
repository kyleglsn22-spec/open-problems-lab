#!/usr/bin/env python3
"""SQ-1: independent checks for the OEIS A320043 perfect-square conjecture.

1. Recomputes a(n) from the OEIS definition for n <= 1500 and confirms the only squares there
   are n = 1, 6, 96 (as the conjecture says), and that a(n) = p^2 (p^2 - 1)/12 whenever
   p = n + 1 is prime.
2. Checks p = 708158977 is prime (deterministic Miller-Rabin bases for n < 3.3e24) and
   p^2 - 12 m^2 = 1 with m = 204427888, so a(p - 1) = (p m)^2.
"""
from math import gcd, isqrt


def a(n):
    return sum((n + 1 - k) ** 2 * k // gcd(n + 1 - k, k) ** 3 for k in range(1, n + 1))


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for b in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        x = pow(b, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


assert [a(n) for n in range(1, 11)] == [1, 6, 13, 50, 37, 196, 189, 384, 351, 1210]
squares = []
for n in range(1, 1501):
    v = a(n)
    if isqrt(v) ** 2 == v:
        squares.append(n)
    if is_prime(n + 1):
        p = n + 1
        assert 12 * v == p * p * (p * p - 1)
assert squares == [1, 6, 96], squares
p, m = 708158977, 204427888
assert is_prime(p) and p * p - 12 * m * m == 1
assert p * p * (p * p - 1) % 12 == 0 and p * p * (p * p - 1) // 12 == (p * m) ** 2
print("a(708158976) =", (p * m) ** 2, "= (", p * m, ")^2")
print("OK: the conjecture fails at n = 708158976")
