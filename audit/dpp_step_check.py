#!/usr/bin/env python3
"""Independent check of claim DPP-1 (Mariet-Sra feasible-step ascent conjecture).
Exact rational arithmetic (fractions), standard library only, plus a float
cross-check of the log-likelihoods. Also reports the Prop. A.1 sufficient bound,
to make clear that a = 5 is feasible only in the positive-definite sense."""
from fractions import Fraction as F
import math

a, b, d = F(337200647, 10**8), F(13116273, 5 * 10**6), F(607953037, 10**8)
L0 = [[a, b], [b, d]]
I = [[F(1), F(0)], [F(0), F(1)]]


def det(M): return M[0][0] * M[1][1] - M[0][1] * M[1][0]
def inv(M):
    t = det(M)
    return [[M[1][1] / t, -M[0][1] / t], [-M[1][0] / t, M[0][0] / t]]
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
def lin(A, B, s=1): return [[A[i][j] + s * B[i][j] for j in range(2)] for i in range(2)]
def sc(c, A): return [[c * x for x in r] for r in A]


def Delta(L):
    # observations {0}, {1}, {0,1}
    Z = lin(lin([[1 / L[0][0], 0], [0, 0]], [[0, 0], [0, 1 / L[1][1]]]), inv(L))
    return lin(sc(F(1, 3), Z), inv(lin(I, L)), -1)


def loglik(L):
    return (math.log(L[0][0]) + math.log(L[1][1]) + math.log(det(L))
            - 3 * math.log(det(lin(I, L))))


L1 = lin(L0, sc(5, mul(mul(L0, Delta(L0)), L0)))
assert L0[0][0] > 0 and det(L0) > 0, "L0 not PD"
assert L1[0][0] > 0 and det(L1) > 0, "L1 not PD"
lhs = L1[0][0] * L1[1][1] * det(L1) / det(lin(I, L1)) ** 3
rhs = L0[0][0] * L0[1][1] * det(L0) / det(lin(I, L0)) ** 3
assert lhs < rhs, "no likelihood drop"
print("L1 =", [[float(x) for x in r] for r in L1])
print("loglik L0 =", loglik(L0), " loglik L1 =", loglik(L1))
assert loglik(L1) < loglik(L0)
# Prop A.1 sufficient bound 1/(1-gamma), gamma = max(lambda_min(L Z), 1/lambda_max(I+L)), Z = first part of Delta
Z = sc(F(1, 3), lin(lin([[1 / a, 0], [0, 0]], [[0, 0], [0, 1 / d]]), inv(L0)))
M = mul(L0, Z)
tr, dt = float(M[0][0] + M[1][1]), float(det(M))
lmin = (tr - math.sqrt(tr * tr - 4 * dt)) / 2
B = lin(I, L0)
trb, dtb = float(B[0][0] + B[1][1]), float(det(B))
lmax = (trb + math.sqrt(trb * trb - 4 * dtb)) / 2
g = max(lmin, 1 / lmax)
print("Prop A.1 sufficient bound 1/(1-gamma) =", 1 / (1 - g), "(a = 5 exceeds it; feasibility here = L1 PD)")
print("DPP-1 check passed.")
