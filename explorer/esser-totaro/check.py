#!/usr/bin/env python3
"""ET-1: independent check that 53 divides both m'_159 and E_159 (Esser–Totaro Conj. 7.4).

Follows ET24 (arXiv:2308.08034) §3 and §7 for n = 2r + 1. Exact integers are far too large
(b_i grows doubly exponentially), so we work modulo 2*53 = 106, which also lets us check that
the two halvings are exact (numerators even) and read off the halved values mod 53.
Also checks the n = 3 values from ET24 exactly (b' = 19, E = 8, m' = 493) and that the
conjecture holds (gcd = 1) for every odd n <= 9 by exact arithmetic (ET24 report it up to n = 30).
"""
from math import gcd


def construct(r, mod=None):
    red = (lambda x: x % mod) if mod else (lambda x: x)
    s = [2]
    for _ in range(r + 1):
        s.append(red(s[-1] * (s[-1] - 1) + 1))
    b = [s[i] for i in range(r + 1)]

    def B(I):  # alternating sum, directly from the ET24 formula
        k = len(I)
        tot = 0
        for j in range(k + 1):
            prod = 1
            for i in I[: k - j]:
                prod = red(prod * b[i])
            tot += (-1) ** j * prod
        return red(tot)

    for i in range(1, r + 2):
        I = [x for q in range(i - 1) for x in (r + 1 + q, r - q)]
        b.append(red(1 + (b[r + 1 - i] - 1) ** 2 * B(I)))
    P = 1
    for j in range(1, 2 * r + 1):
        P = red(P * b[j])
    t1 = B([x for q in range(r) for x in (r + 1 + q, r - q)])
    g1 = B([x for q in range(r) for x in (1 + q, 2 * r - q)])
    return s, b, P, t1, g1


def exact(r):
    s, b, P, t1, g1 = construct(r)
    num_b, num_E = 1 + P + (s[1] - 1) * t1, P + 1
    assert num_b % 2 == 0 and num_E % 2 == 0
    bp, E = num_b // 2, num_E // 2
    mp = b[0] * bp * g1 - b[0] + 1
    return bp, E, mp


bp, E, mp = exact(1)
assert (bp, E, mp) == (19, 8, 493), (bp, E, mp)
for r in range(1, 5):
    bp, E, mp = exact(r)
    assert gcd(mp, E) == 1, r
print("n = 3 matches ET24; gcd(m', E) = 1 for all odd n <= 9")

r, M = 79, 106
s, b, P, t1, g1 = construct(r, M)
num_b, num_E = (1 + P + (s[1] - 1) * t1) % M, (P + 1) % M
assert num_b % 2 == 0 and num_E % 2 == 0  # halvings exact
bp53, E53 = (num_b // 2) % 53, (num_E // 2) % 53
mp53 = (b[0] * bp53 * g1 - b[0] + 1) % 53
print(f"n = 159: E mod 53 = {E53}, m' mod 53 = {mp53}, b' mod 53 = {bp53}")
assert E53 == 0 and mp53 == 0
print("OK: 53 divides both m'_159 and E_159")
