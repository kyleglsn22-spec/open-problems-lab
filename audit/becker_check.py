#!/usr/bin/env python3
"""Independent check for BK-1 (Becker's conjecture, arXiv 2611.11750 Thm 3.2, d = 3).

Checks with sympy that, for P = S3(x) S3(y) / 6 with three x and three y variables,
(P-1)^3 + (P+1)^3 + (-P)^3 + (-P)^3 == S3(x) S3(y) exactly, and that every summand is nonzero.
Also checks the general odd-d identity sum_i (-1)^i C(d-1,i) (P + i - (d-1)/2)^d = d! P for d = 3, 5, 7.
"""
import sympy as sp
from math import comb, factorial

x = sp.symbols('x1:4'); y = sp.symbols('y1:4')
S3x = sum(v**3 for v in x); S3y = sum(v**3 for v in y)
P = S3x * S3y / 6
zs = [P - 1, P + 1, -P, -P]
assert sp.expand(sum(z**3 for z in zs) - S3x * S3y) == 0, "identity fails"
for z in zs:
    assert sp.expand(z) != 0
    assert z.subs({v: 1 for v in x + y}) != 0
print("d=3, r=s=3: S3(x)S3(y) is a sum of 4 nonzero cubes over Q (4 < 9)")

t = sp.symbols('t')
for d in (3, 5, 7):
    lhs = sum((-1)**i * comb(d - 1, i) * (t + i - sp.Rational(d - 1, 2))**d for i in range(d))
    assert sp.expand(lhs - factorial(d) * t) == 0
    print(f"finite-difference identity OK for d={d} ({2**(d-1)} summands)")
print("ALL CHECKS PASS")
