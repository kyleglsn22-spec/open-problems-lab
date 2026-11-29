#!/usr/bin/env python3
"""Independent check for LW-1 (Lin–Wimmer rank conjecture, arXiv 2609.07113 Section 3).

A = B = J2(0) ⊕ J1(0), C = diag(1, 0, 1) over Q.
1. Symbolically: every 2x2 minor argument. AX - XB - C has the minors 1 - x21 (rows/cols {1,3}) and x21
   (rows/cols {2,3}), so its rank is >= 2 for every X; X = 0 gives rank 2. So alpha = 2.
2. P0 is invertible (det 1) and P0 M_C - M_0 P0 has rank 1, so gamma <= 1 (in fact = 1 by Roth).
3. Random search: no X among many random integer matrices gives rank < 2.
"""
import random
import sympy as sp

A = sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]])
C = sp.Matrix([[1, 0, 0], [0, 0, 0], [0, 0, 1]])
X = sp.Matrix(3, 3, sp.symbols('x11 x12 x13 x21 x22 x23 x31 x32 x33'))
M = A * X - X * A - C
x21 = X[1, 0]
assert sp.simplify(M.extract([0, 2], [0, 2]).det() - (1 - x21)) == 0
assert sp.simplify(M.extract([1, 2], [1, 2]).det() - x21) == 0
assert (-C).rank() == 2
print("alpha = 2: minors 1 - x21 and x21 cannot both vanish; X = 0 attains rank 2")

Z = sp.zeros(3, 3)
MC = sp.Matrix(sp.BlockMatrix([[A, C], [Z, A]]))
M0 = sp.Matrix(sp.BlockMatrix([[A, Z], [Z, A]]))
P0 = sp.Matrix([[1, 0, 0, 0, 0, 0], [0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0],
                [0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0]])
assert P0.det() == 1
D = P0 * MC - M0 * P0
assert D.rank() == 1 and D[1, 4] == 1 and sum(abs(v) for v in D) == 1
print("gamma <= 1: det P0 = 1 and P0 M_C - M_0 P0 = E_{2,5}")

random.seed(1)
for _ in range(2000):
    Xr = sp.Matrix(3, 3, [random.randint(-3, 3) for _ in range(9)])
    assert (A * Xr - Xr * A - C).rank() >= 2
print("random X: rank always >= 2 (2000 samples)")
print("ALL CHECKS PASS")
