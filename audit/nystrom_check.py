#!/usr/bin/env python3
"""Independent exact check of NY-1 (Colbrook's SDD Nystrom counterexample).

L0 (3x3, base {}) and L4 (4x4, base {3}), gamma = 1, K = (L + I)^{-1}.  Computes the
Nystrom residual K - K[:,S] K[S,S]^{-1} K[S,:] directly for the four sets
A, A+i, A+j, A+i+j, checks it is PSD (all principal minors >= 0), takes its trace (= nuclear
norm), and evaluates the four-point difference.  Exact fractions only; it does
not read the Lean file.
"""
from fractions import Fraction as F
from itertools import combinations



def det(A):
    if not A:
        return F(1)
    return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)))


def inv(A):
    d, m = det(A), len(A)
    return [[(-1) ** (i + j) * det([r[:i] + r[i + 1:] for k, r in enumerate(A) if k != j]) / d
             for j in range(m)] for i in range(m)]


def check(L0, base, i, j, expected):
    n = len(L0)
    # SDD and positive definite (Sylvester)
    assert all(L0[a][a] >= sum(abs(L0[a][b]) for b in range(n) if b != a) for a in range(n))
    assert all(det([r[:k] for r in L0[:k]]) > 0 for k in range(1, n + 1))
    K = inv([[F(L0[a][b] + (a == b)) for b in range(n)] for a in range(n)])
    E = {}
    for S in [base, base + [i], base + [j], base + [i, j]]:
        E[tuple(S)] = error(K, n, S)
    vals = list(E.values())
    delta = vals[0] - vals[1] - vals[2] + vals[3]
    print({k: str(v) for k, v in E.items()}, "four-point difference =", delta)
    assert delta == expected


def error(K, n, S):
    S = list(S)
    if S:
        Ki = inv([[K[a][b] for b in S] for a in S])
        N = [[sum(K[i][a] * Ki[x][y] * K[b][j] for x, a in enumerate(S) for y, b in enumerate(S))
              for j in range(n)] for i in range(n)]
    else:
        N = [[F(0)] * n for _ in range(n)]
    R = [[K[i][j] - N[i][j] for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        for I in combinations(range(n), k):
            assert det([[R[a][b] for b in I] for a in I]) >= 0
    return sum(R[i][i] for i in range(n))


check([[3, 1, -2], [1, 3, -2], [-2, -2, 4]], [], 0, 1, F(-7, 2040))
check([[39, 10, -20, -1], [10, 39, -20, -1], [-20, -20, 49, -1], [-1, -1, -1, 4]], [3], 0, 1, F(-7, 20400))
