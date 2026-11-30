"""Cross-check for IN-1 (Ingram's Conjecture 4 on Hénon maps), independent of the Lean code, in exact rationals.

f_{c,d}(x, y) = (y, y^2 + c - d x). Ferudun (zenodo 10.5281/zenodo.23445974), Thm 1.1:
(a) d != 1, t = (1-d)/4, c = -(29d^2 - 38d + 29)/16: (-1/2+7t, -1/2+t) has exact period 3.
(b) d = 1, mu != 0, c = -1 - (mu - 1/2)^2: (-1/2-mu, -1/2+mu) has exact period 3.
(c) d != 0: the explicit 4-cycle (p, q) -> (q, r) -> (r, r) -> (r, p).
Also the integral example d = 3, c = -11: (-4,-1) -> (-1,2) -> (2,-4).
"""
from fractions import Fraction as F

def f(c, d, P):
    x, y = P
    return (y, y * y + c - d * x)

def period(c, d, P, maxn=12):
    Q = P
    for n in range(1, maxn + 1):
        Q = f(c, d, Q)
        if Q == P:
            return n
    return None

ds = [F(a, b) for a in range(-12, 13) for b in range(1, 8)]
for d in ds:
    if d != 1:
        t = (1 - d) / 4
        c = -(29 * d * d - 38 * d + 29) / 16
        assert period(c, d, (F(-1, 2) + 7 * t, F(-1, 2) + t)) == 3
    if d != 0:
        p = (1 - 2 * d - d ** 3) / (2 * d); q = (d ** 3 - 2 * d * d - 1) / (2 * d); r = (d ** 3 + 1) / (2 * d)
        c = -(d ** 6 - 2 * d ** 5 + 2 * d ** 4 + 2 * d ** 3 + 2 * d * d - 2 * d + 1) / (4 * d * d)
        assert f(c, d, (p, q)) == (q, r) and f(c, d, (q, r)) == (r, r) and f(c, d, (r, r)) == (r, p)
        assert period(c, d, (p, q)) == 4, d
for mu in [F(a, b) for a in range(-9, 10) if a for b in range(1, 6)]:
    assert period(-1 - (mu - F(1, 2)) ** 2, F(1), (F(-1, 2) - mu, F(-1, 2) + mu)) == 3
assert period(F(-11), F(3), (F(-4), F(-1))) == 3
print("ok: rational 3-cycles for", len(ds), "values of delta (and delta = 1 family); 4-cycle identities hold")
