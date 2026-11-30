#!/usr/bin/env python3
"""Independent check for DU-1 (Jurasic-Jurasic counterexample to Dujella's Conjecture 1.4.5 / Problem 4.8).

Recomputes c_15, x_15 from the Pell recurrence (11) of arXiv:2608.22635v2 and checks the claims.
"""
from math import isqrt

T, S = 1, 1
for _ in range(15):
    T, S = 24 * T + 115 * S, 5 * T + 24 * S
assert (T, S) == (47629391928872028421837349, 9931414749943516928215699)
c = (S * S - 1) // 5
assert 5 * c + 1 == S * S and 115 * c + 1 == T * T
assert (c - 120) % 575 == 0
x = (c - 120) // 575  # c = 575 x + 120 (eq. 22)
assert c == 19726599787079129775103071759543738099950374011720
assert x == 34307130064485443087135776973119544521652824368


def sq(n):
    return n >= 0 and isqrt(n) ** 2 == n


a, b = 5, 115
assert sq(a * b + 1) and sq(a * c + 1) and sq(b * c + 1)
y = c * x + 1
assert y * y == (a * x + 1) * (b * x + 1) * (c * x + 1)
assert not sq(a * x + 1) and not sq(b * x + 1) and not sq(c * x + 1)
P = (a * b + 1) * (a * c + 1) * (b * c + 1)
r = isqrt(P)
assert r * r == P
dm, dp = a + b + c + 2 * a * b * c - 2 * r, a + b + c + 2 * a * b * c + 2 * r
assert 0 < dm < x < dp
print("ok: {5,115,c15} Diophantine triple, (x15, c15*x15+1) on the curve, three nonsquare factors, d- < x15 < d+")
