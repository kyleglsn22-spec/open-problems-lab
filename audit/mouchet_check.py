#!/usr/bin/env python3
"""Independent check for MC-1 (Mouchet's eight-point conjecture (C8), Zhao arXiv:2610.03207).

Computes the angular sum F8 (sum over the 8*C(7,2) = 168 (vertex, pair) terms of the cosine) directly from
coordinates with 50-digit mpmath arithmetic, for
  * the paper's antiprism A(h) at h0 = sqrt(1 + 2 sqrt 2)/2 (should equal C0) and at h1 = 489/500;
  * the Lean file's rational configuration (Pythagorean rotation 4059/5741, 4060/5741; h = 1383/1000),
and compares with Mouchet's constant C0.
"""
import itertools
from mpmath import mp, mpf, sqrt, cos, sin, pi

mp.dps = 50


def F8(P):
    tot = mpf(0)
    for i in range(8):
        for j, k in itertools.combinations([t for t in range(8) if t != i], 2):
            a = [P[j][t] - P[i][t] for t in range(3)]
            b = [P[k][t] - P[i][t] for t in range(3)]
            tot += sum(x * y for x, y in zip(a, b)) / (sqrt(sum(x * x for x in a)) * sqrt(sum(x * x for x in b)))
    return tot


s = sqrt(2)
C0 = 16 * (mpf(4) / 5 + 1 / s + 1 / sqrt(5) + 4 * (1 + s) / (sqrt(5) * sqrt(5 + 4 * s)) + (3 + 2 * s) / sqrt(5 + 4 * s)
           - 1 / (5 + 4 * s))


def antiprism(h):
    R = 1 / s
    P = [(R * cos(j * pi / 2), R * sin(j * pi / 2), -h / 2) for j in range(4)]
    P += [(R * cos(pi / 4 + j * pi / 2), R * sin(pi / 4 + j * pi / 2), h / 2) for j in range(4)]
    return P


a, b, c, H = mpf(4059), mpf(4060), mpf(5741), mpf(1383) / 1000
assert a * a + b * b == c * c
rational = [(1, 0, -H / 2), (0, 1, -H / 2), (-1, 0, -H / 2), (0, -1, -H / 2),
            (a / c, b / c, H / 2), (-b / c, a / c, H / 2), (-a / c, -b / c, H / 2), (b / c, -a / c, H / 2)]
rational = [tuple(mpf(v) for v in p) for p in rational]

h0 = sqrt(1 + 2 * s) / 2
print("C0                 =", mp.nstr(C0, 20))
print("F8(A(h0))          =", mp.nstr(F8(antiprism(h0)), 20))
print("F8(A(489/500))     =", mp.nstr(F8(antiprism(mpf(489) / 500)), 20))
fr = F8(rational)
print("F8(Lean rational)  =", mp.nstr(fr, 20), " excess over C0 =", mp.nstr(fr - C0, 6))
assert abs(F8(antiprism(h0)) - C0) < mpf(10) ** -30
assert fr - C0 > mpf(10) ** -6
print("ALL CHECKS PASS")
