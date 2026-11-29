#!/usr/bin/env python3
"""Independent check for VN-1 (Volčič conjecture, Yan–Yang arXiv:2610.01804 Prop. 3.1).

1. rank(I - XY) == rank(I - YX): exact rational ranks (own Gaussian elimination) on many random integer
   matrices, including constructed cases where I - XY is singular (XY has eigenvalue 1 with multiplicity),
   and non-square-friendly cases with singular X or Y.
2. Shift operators truncated to the first N basis vectors: L R e_k = e_k for every k < N-1 and
   (R L - I) e_0 = -e_0, so no algebra map with x -> L, y -> R can kill yx - 1 while killing xy - 1.
"""
import random
from fractions import Fraction


def rank(M):
    A = [[Fraction(x) for x in row] for row in M]
    n, m = len(A), len(A[0]) if A else 0
    r = 0
    for c in range(m):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c] / A[r][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[r])]
        r += 1
    return r


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def inv(M):
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        p = A[c][c]
        A[c] = [a / p for a in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [a - f * b for a, b in zip(A[i], A[c])]
    return [row[n:] for row in A]


def I_minus(M):
    n = len(M)
    return [[int(i == j) - M[i][j] for j in range(n)] for i in range(n)]


random.seed(1)
tests = 0
seen = set()
for trial in range(400):
    n = random.randint(1, 6)
    X = [[random.randint(-2, 2) for _ in range(n)] for _ in range(n)]
    if trial % 2 == 0:
        # force XY to have eigenvalue 1 with multiplicity s: XY = P D P^{-1}, D diag with s ones, then Y = X^{-1} XY
        while rank(X) < n:
            X = [[random.randint(-2, 2) for _ in range(n)] for _ in range(n)]
        s = random.randint(0, n)
        P = [[random.randint(-2, 2) for _ in range(n)] for _ in range(n)]
        while rank(P) < n:
            P = [[random.randint(-2, 2) for _ in range(n)] for _ in range(n)]
        D = [[(1 if i < s else random.choice([0, 2, -1, 3])) * int(i == j) for j in range(n)] for i in range(n)]
        Y = mul(inv(X), mul(P, mul(D, inv(P))))
    else:
        Y = [[random.randint(-2, 2) for _ in range(n)] for _ in range(n)]
    r1, r2 = rank(I_minus(mul(X, Y))), rank(I_minus(mul(Y, X)))
    assert r1 == r2, (X, Y, r1, r2)
    seen.add((n, r1))
    tests += 1
print(f"rank(I-XY) == rank(I-YX) on {tests} random pairs; (n, rank) values seen: {sorted(seen)}")

N = 12
L = [[int(j == i + 1) for j in range(N)] for i in range(N)]   # L e_{k+1} = e_k, L e_0 = 0
R = [[int(i == j + 1) for j in range(N)] for i in range(N)]   # R e_k = e_{k+1} (truncated)
LR, RL = mul(L, R), mul(R, L)
assert all(LR[i][k] == int(i == k) for k in range(N - 1) for i in range(N))
assert all(RL[i][0] == 0 for i in range(N))  # (RL - I) e_0 = -e_0
print("shift operators: LR = I on e_0..e_{N-2}, RL e_0 = 0: OK")
print("ALL CHECKS PASS")
