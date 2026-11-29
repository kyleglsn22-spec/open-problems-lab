#!/usr/bin/env python3
"""Independent check of HC-5 (Meng–Yang, arXiv:2607.22198v2, Thm 6.1).

Builds Psi = A^2 + 13 A + 2 B directly from the formulas, computes the full 5 x 5 Hessian
symbolically and expands its determinant exactly (no block identity is used), then evaluates
the gradient at P+ = (1, -3/2, 0, 0, 0) and P- = (-1, 3/2, 0, 0, 0).
"""
from sympy import Rational, symbols, expand, diff, Matrix, Poly

x1, x2, y1, y2, y3 = V = symbols("x1 x2 y1 y2 y3")
u = 1 + x1 * x2
F1 = [u**3, 3 * x1 * u**2, -x1**3]
F0 = [3 * x1**2 * x2**4 + 7 * x1 * x2**3 + 4 * x2**2,
      9 * x1**2 * x2**3 + 12 * x1 * x2**2 + x2,
      -3 * x1**2 * x2 + 2 * x1]
y = [y1, y2, y3]
A = sum(yi * f for yi, f in zip(y, F1))
B = sum(yi * f for yi, f in zip(y, F0))
Psi = expand(A**2 + 13 * A + 2 * B)

P = Poly(Psi, *V)
print("degree", P.total_degree(), "monomials", len(P.terms()))
assert all(c.is_integer for c in P.coeffs()), "Psi should have integer coefficients"

# Alpöge's map F0 + x3 F1 has Jacobian determinant -2.
x3 = symbols("x3")
Fmap = [F0[i] + x3 * F1[i] for i in range(3)]
jac = expand(Matrix(3, 3, lambda i, j: diff(Fmap[i], [x1, x2, x3][j])).det(method="berkowitz"))
print("Jacobian of Alpoge map:", jac)
assert jac == -2

H = Matrix(5, 5, lambda i, j: diff(Psi, V[i], V[j]))
d = expand(H.det(method="berkowitz"))
print("det Hess Psi =", d)
assert d == 128

grad = [diff(Psi, v) for v in V]
Pp = {x1: 1, x2: Rational(-3, 2), y1: 0, y2: 0, y3: 0}
Pm = {x1: -1, x2: Rational(3, 2), y1: 0, y2: 0, y3: 0}
gp = [g.subs(Pp) for g in grad]
gm = [g.subs(Pm) for g in grad]
print("grad Psi(P+) =", gp)
print("grad Psi(P-) =", gm)
assert gp == gm == [0, 0, Rational(-1, 2), 0, 0]
print("HC-5 check passed")
