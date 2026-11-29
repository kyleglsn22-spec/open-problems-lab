#!/usr/bin/env python3
"""Independent check for BS-1 (Berndt–Straub Conjecture 7.9, Pathak arXiv:2610.18065).

Computes the generalized Bernoulli numbers B_{j,chi} for chi = (./163) from the GENERATING FUNCTION
  sum_{a=1}^{q} chi(a) t e^{a t} / (e^{q t} - 1) = sum_j B_{j,chi} t^j / j!
(power-series arithmetic with exact fractions, Legendre symbol by brute-force squares), i.e. not the finite
formula used in Lean. Then builds S_6(x; chi, chi), checks it equals (21322561 x^4 + 64310700 x^2 + 21322561)/12,
and finds its roots numerically (all four have |x| != 1).
"""
from fractions import Fraction as F
from math import factorial
import cmath

q = 163
squares = {(b * b) % q for b in range(1, q)}
chi = lambda a: 0 if a % q == 0 else (1 if a % q in squares else -1)
N = 8  # number of series terms


def exp_series(c, n):  # e^{c t}
    return [F(c) ** k / factorial(k) for k in range(n)]


def mul(a, b, n):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(n)]


def inv(a, n):
    out = [F(1) / a[0]]
    for k in range(1, n):
        out.append(-sum(a[i] * out[k - i] for i in range(1, k + 1)) / a[0])
    return out


# t / (e^{qt} - 1) = 1 / ((e^{qt}-1)/t)
den = [F(q) ** (k + 1) / factorial(k + 1) for k in range(N)]
base = inv(den, N)
num = [F(0)] * N
for a in range(1, q + 1):
    ea = exp_series(a, N)
    num = [x + chi(a) * y for x, y in zip(num, ea)]
gen = mul(num, base, N)
B = [gen[j] * factorial(j) for j in range(N)]
print("B_{j,chi163}, j = 0..6:", [str(x) for x in B[:7]])
assert B[1] == -1 and B[3] == 13890 and B[5] == -213225610 and B[0] == B[2] == B[4] == B[6] == 0
k = 6
coef = {}
for s in range(k + 1):
    c = B[s] * B[k - s] / (factorial(s) * factorial(k - s))
    e = k - s - 1
    if c:
        coef[e] = coef.get(e, 0) + c
print("S_6 coefficients by power:", {e: str(c) for e, c in sorted(coef.items())})
assert coef == {4: F(21322561, 12), 2: F(64310700, 12), 0: F(21322561, 12)}
a, b = 21322561, 64310700
for sgn in (1, -1):
    y = (-b + sgn * cmath.sqrt(b * b - 4 * a * a)) / (2 * a)
    for x in (cmath.sqrt(y), -cmath.sqrt(y)):
        print(f"root x = {x:.6f}, |x| = {abs(x):.6f}")
        assert abs(abs(x) - 1) > 0.1
print("ALL CHECKS PASS")
