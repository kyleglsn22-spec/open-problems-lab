#!/usr/bin/env python3
"""Certificates for Lab/Nystrom/Main.lean (Colbrook's examples, gamma = 1).

For L in {L0 (3x3, A = {}), L4 (4x4, A = {3})}: K = (L + I)^{-1}; for each of the
four selected sets S: P_S = inverse of K_SS padded with zeros, residual
R_S = K - K P_S K, and an LDL^T factorization R_S = U^T diag(d) U. Also an LDL^T
factorization of L itself. The Lean kernel re-checks everything, so this script
is not trusted. Prints Lean definitions.
"""
from fractions import Fraction as F


def inv(A):
    n = len(A)
    X = [[F(x) for x in row] + [F(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if X[r][c] != 0)
        X[c], X[p] = X[p], X[c]
        X[c] = [x / X[c][c] for x in X[c]]
        for r in range(n):
            if r != c:
                f = X[r][c]
                X[r] = [a - f * b for a, b in zip(X[r], X[c])]
    return [row[n:] for row in X]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def ldl(R):
    n = len(R)
    A = [[F(x) for x in row] for row in R]
    Lw = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    D = [F(0)] * n
    for c in range(n):
        D[c] = A[c][c]
        if D[c] == 0:
            assert all(A[r][c] == 0 for r in range(n))
            continue
        for r in range(c + 1, n):
            Lw[r][c] = A[r][c] / D[c]
        for r in range(c + 1, n):
            for s in range(c + 1, n):
                A[r][s] -= Lw[r][c] * D[c] * Lw[s][c]
    assert all(d >= 0 for d in D)
    return [[Lw[j][i] for j in range(n)] for i in range(n)], D


def fmt(q):
    q = F(q)
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator} / {q.denominator}"


def mat(A):
    return "!![" + "; ".join(", ".join(fmt(x) for x in row) for row in A) + "]"


def vec(v):
    return "![" + ", ".join(fmt(x) for x in v) + "]"


def emit(tag, L, A, i, j):
    n = len(L)
    K = inv([[L[a][b] + (a == b) for b in range(n)] for a in range(n)])
    print(f"def K{tag} : Matrix (Fin {n}) (Fin {n}) ℚ := {mat(K)}")
    U, D = ldl(L)
    print(f"def U{tag} : Matrix (Fin {n}) (Fin {n}) ℚ := {mat(U)}\ndef d{tag} : Fin {n} → ℚ := {vec(D)}")
    tr = []
    for name, S in [("A", A), ("Ai", A + [i]), ("Aj", A + [j]), ("Aij", A + [i, j])]:
        P = [[F(0)] * n for _ in range(n)]
        if S:
            Pi = inv([[K[a][b] for b in S] for a in S])
            for x, a in enumerate(S):
                for y, b in enumerate(S):
                    P[a][b] = Pi[x][y]
        KPK = mul(mul(K, P), K)
        R = [[K[a][b] - KPK[a][b] for b in range(n)] for a in range(n)]
        Ur, Dr = ldl(R)
        tr.append(sum(R[a][a] for a in range(n)))
        sset = "{" + ", ".join(str(x) for x in sorted(S)) + "}" if S else "∅"
        print(f"def cert{tag}{name} : Cert {n} {sset} :=\n  ⟨{mat(P)},\n   {mat(Ur)},\n   {vec(Dr)}⟩")
    print(f"-- traces {[str(t) for t in tr]}, difference {tr[0] - tr[1] - tr[2] + tr[3]}")


emit("3", [[3, 1, -2], [1, 3, -2], [-2, -2, 4]], [], 0, 1)
emit("4", [[39, 10, -20, -1], [10, 39, -20, -1], [-20, -20, 49, -1], [-1, -1, -1, 4]], [3], 0, 1)
