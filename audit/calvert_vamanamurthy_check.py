#!/usr/bin/env python3
"""Independent check for CV-1 (Calvert–Vamanamurthy question, arXiv:2611.02068 Thm 2.1, a = b = 1).

p(x, y, z) = y^2 + (1 + y) z^2 + (z - x (1 + y))^2.
Expands p into monomials (own tiny polynomial code), prints its degree, differentiates each monomial,
checks the gradient formulas used in Lean, checks p(3, -2, -3) = -5, and samples a grid of rational
points near the origin to confirm p >= 0 there. Exact arithmetic only.
"""
from fractions import Fraction
from itertools import product


def mul(a, b):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            e = tuple(i + j for i, j in zip(ea, eb))
            out[e] = out.get(e, 0) + ca * cb
    return {e: c for e, c in out.items() if c}


def add(*ps):
    out = {}
    for q in ps:
        for e, c in q.items():
            out[e] = out.get(e, 0) + c
    return {e: c for e, c in out.items() if c}


def scal(k, a):
    return {e: k * c for e, c in a.items()}


ONE = {(0, 0, 0): 1}
X, Y, Z = {(1, 0, 0): 1}, {(0, 1, 0): 1}, {(0, 0, 1): 1}
h = add(Z, scal(-1, mul(X, add(ONE, Y))))
p = add(mul(Y, Y), mul(add(ONE, Y), mul(Z, Z)), mul(h, h))


def d(q, i):
    out = {}
    for e, c in q.items():
        if e[i]:
            f = list(e); f[i] -= 1
            out[tuple(f)] = out.get(tuple(f), 0) + c * e[i]
    return {e: c for e, c in out.items() if c}


def ev(q, v):
    return sum(c * v[0] ** e[0] * v[1] ** e[1] * v[2] ** e[2] for e, c in q.items())


print("monomials of p:", sorted(p.items()))
print("total degree:", max(sum(e) for e in p))
# gradient formulas used in Lean
g0 = scal(-2, mul(add(ONE, Y), h))
g1 = add(scal(2, Y), mul(Z, Z), scal(-2, mul(X, h)))
g2 = add(scal(2, mul(add(ONE, Y), Z)), scal(2, h))
assert d(p, 0) == g0 and d(p, 1) == g1 and d(p, 2) == g2
print("gradient formulas: OK")
assert ev(p, (3, -2, -3)) == -5 and ev(p, (0, 0, 0)) == 0
print("p(3,-2,-3) = -5, p(0) = 0: OK")
grid = [Fraction(i, 10) for i in range(-9, 10)]
assert all(ev(p, v) >= 0 for v in product(grid, repeat=3))
print("p >= 0 on the grid (-0.9..0.9)^3: OK")
print("ALL CHECKS PASS")
