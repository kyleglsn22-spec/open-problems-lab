#!/usr/bin/env python3
"""Independent exact check of LY-1 (Pang's counterexample to Lin's Conjecture 5.1, m = 4).

Works in Q(sqrt 3) exactly (numbers a + b*sqrt3 with rational a, b).  For the projections A_j onto the
lines at angles 0, pi/6, pi/3, pi/2 and p = (5/2, 10, 10, 5/2) it checks:
  * each A_j is symmetric idempotent (so A_j^{p_j} = A_j) and sum 1/p_j = 1,
  * A_1 A_2 A_3 A_4 = c e_1 e_2^T with c = 3 sqrt3 / 8, so |A_1...A_4| = c A_4 has top eigenvalue c,
  * (3/5) I - sum A_j / p_j is positive semidefinite (trace >= 0 and det >= 0, 2 x 2),
  * c > 3/5 (since 675 > 576).
Any unitary U with U |X| U* <= RHS would force c <= 3/5.  Does not read the Lean file.
"""
from fractions import Fraction as F


class Q3:
    def __init__(s, a, b=0):
        s.a, s.b = F(a), F(b)

    def __add__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a + o.a, s.b + o.b)

    __radd__ = __add__

    def __neg__(s):
        return Q3(-s.a, -s.b)

    def __sub__(s, o):
        return s + (-(o if isinstance(o, Q3) else Q3(o)))

    def __mul__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a * o.a + 3 * s.b * o.b, s.a * o.b + s.b * o.a)

    __rmul__ = __mul__

    def __eq__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return s.a == o.a and s.b == o.b

    def sign(s):  # sign of a + b sqrt3, exactly
        a, b = s.a, s.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if (a > 0) == (b > 0):
            return 1 if a > 0 else -1
        # opposite signs: compare a^2 with 3 b^2
        d = a * a - 3 * b * b
        return ((1 if a > 0 else -1) if d > 0 else (1 if b > 0 else -1)) if d != 0 else 0


r3 = Q3(0, 1)
half = F(1, 2)
us = [(Q3(1), Q3(0)), (r3 * half, Q3(half)), (Q3(half), r3 * half), (Q3(0), Q3(1))]


def outer(u):
    return [[u[i] * u[j] for j in range(2)] for i in range(2)]


def mm(X, Y):
    return [[X[i][0] * Y[0][j] + X[i][1] * Y[1][j] for j in range(2)] for i in range(2)]


A = [outer(u) for u in us]
for M in A:
    assert mm(M, M) == M and M[0][1] == M[1][0]
p = [F(5, 2), F(10), F(10), F(5, 2)]
assert sum(1 / x for x in p) == 1
X = mm(mm(mm(A[0], A[1]), A[2]), A[3])
c = Q3(0, F(3, 8))
assert X == [[Q3(0), c], [Q3(0), Q3(0)]]
H = [[sum((1 / p[j]) * A[j][i][k] for j in range(4)) for k in range(2)] for i in range(2)]
G = [[Q3(F(3, 5) if i == k else 0) - H[i][k] for k in range(2)] for i in range(2)]
tr = G[0][0] + G[1][1]
det = G[0][0] * G[1][1] - G[0][1] * G[1][0]
assert tr.sign() >= 0 and det.sign() >= 0 and G[0][0].sign() >= 0
assert (c - F(3, 5)).sign() > 0
print("H =", [[(e.a, e.b) for e in row] for row in H])
print("c = 3*sqrt3/8 > 3/5; (3/5)I - H is PSD (trace", (tr.a, tr.b), "det", (det.a, det.b), ")")
print("OK")
