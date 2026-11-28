#!/usr/bin/env python3
"""Independent exact check of KR-1 (Koide's counterexample to Karp's Conjecture 6).

Builds f from (1+z)^6 (1+18z)^3, forms F(x+s, z) = sum_k f_k (x+s)_k z^k / k! as exact bivariate
polynomials, expands the 3x3 Toeplitz determinant det[F(x+j-i, z)], extracts 9! [z^9], and checks
  * P_9^(3)(x) = 1451520 (x+2) q(x) with q = 68941398643 x^2 + 219138244189 x + 174175550276,
  * disc(q) < 0 (so P has two nonreal zeros),
  * the generating polynomial has only the real nonpositive roots -1 (x6), -1/18 (x3).
Also re-derives Kielhorn's earlier example f_k = C(11,k), r = 3, n = 11 (zenodo 10.5281/zenodo.21892106).
Exact fractions only; does not read the Lean file.
"""
from fractions import Fraction as Fr
from math import factorial, comb
from collections import defaultdict


def mul(a, b):
    r = defaultdict(Fr)
    for (i, j), u in a.items():
        for (k, l), v in b.items():
            r[(i + k, j + l)] += u * v
    return dict(r)


def lin(*terms):
    r = defaultdict(Fr)
    for c, a in terms:
        for k, v in a.items():
            r[k] += c * v
    return dict(r)


def poly_from_factors(factors):
    p = [1]
    for c0, c1 in factors:
        q = [0] * (len(p) + 1)
        for i, c in enumerate(p):
            q[i] += c * c0
            q[i + 1] += c * c1
        p = q
    return p


def P(f, n, r=3):
    def rf(s, k):
        out = {(0, 0): Fr(1)}
        for j in range(k):
            out = mul(out, {(1, 0): Fr(1), (0, 0): Fr(s + j)})
        return out

    def F(s):
        return lin(*[(Fr(c, factorial(k)), {(i, k): v for (i, _), v in rf(s, k).items()})
                     for k, c in enumerate(f)])

    M = [[F(j - i) for j in range(r)] for i in range(r)]
    t = lambda a, b, c: mul(mul(a, b), c)
    D = lin((1, t(M[0][0], M[1][1], M[2][2])), (1, t(M[0][1], M[1][2], M[2][0])),
            (1, t(M[0][2], M[1][0], M[2][1])), (-1, t(M[0][2], M[1][1], M[2][0])),
            (-1, t(M[0][0], M[1][2], M[2][1])), (-1, t(M[0][1], M[1][0], M[2][2])))
    out = [Fr(0)] * (r * n + 1)
    for (i, j), v in D.items():
        if j == n:
            out[i] += v * factorial(n)
    while out and out[-1] == 0:
        out.pop()
    return out


def polymul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            r[i + j] += u * v
    return r


f = poly_from_factors([(1, 1)] * 6 + [(1, 18)] * 3)
assert f == [1, 60, 1311, 12494, 50667, 107736, 131545, 93366, 35964, 5832] and all(c > 0 for c in f)
p9 = P(f, 9)
q = [174175550276, 219138244189, 68941398643]
assert p9 == [1451520 * c for c in polymul([2, 1], q)], p9
disc = q[1] ** 2 - 4 * q[0] * q[2]
assert disc == -10054115528626434151
print("Koide: P_9^(3) = 1451520 (x+2) q(x), disc(q) =", disc)

g = [comb(11, k) for k in range(12)]
p11 = P(g, 11)
cub = [5880, 9926, 5349, 883]
base = polymul(polymul([2, 1], [3, 1]), cub)
ratio = p11[0] / base[0]
assert p11 == [ratio * c for c in base] and ratio > 0
a, b, c, d = cub[3], cub[2], cub[1], cub[0]
dc = 18 * a * b * c * d - 4 * b ** 3 * d + b ** 2 * c ** 2 - 4 * a * c ** 3 - 27 * a ** 2 * d ** 2
assert dc < 0
print("Kielhorn: P_11^(3) =", ratio, "(x+2)(x+3) cubic, disc(cubic) =", dc)
print("OK")
