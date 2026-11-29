#!/usr/bin/env python3
"""Independent check of claim DR-1 (Chalmers' real counterexample to the Drury
permanent conjecture). Exact integer arithmetic, standard library only.

Permanents are computed twice: by brute force over all permutations and by
Ryser's formula. Positive semidefiniteness follows from A = X X^T, which is
checked entrywise against the matrix used in Lean.
"""
import itertools

X = [[1, 0, 0], [0, 0, 1], [1, 0, 3], [-1, 0, 3],
     [1, -4, -2], [-1, 4, -2], [1, 4, -2], [1, 4, 2]]
A = [[sum(X[i][k] * X[j][k] for k in range(3)) for j in range(8)] for i in range(8)]

A_LEAN = [[1, 0, 1, -1, 1, -1, 1, 1],
          [0, 1, 3, 3, -2, -2, -2, 2],
          [1, 3, 10, 8, -5, -7, -5, 7],
          [-1, 3, 8, 10, -7, -5, -7, 5],
          [1, -2, -5, -7, 21, -13, -11, -19],
          [-1, -2, -7, -5, -13, 21, 19, 11],
          [1, -2, -5, -7, -11, 19, 21, 13],
          [1, 2, 7, 5, -19, 11, 13, 21]]


def per_brute(M):
    n = len(M)
    total = 0
    for s in itertools.permutations(range(n)):
        p = 1
        for i in range(n):
            p *= M[i][s[i]]
            if p == 0:
                break
        total += p
    return total


def per_ryser(M):
    n = len(M)
    total = 0
    for mask in range(1, 1 << n):
        cols = [j for j in range(n) if mask >> j & 1]
        prod = 1
        for i in range(n):
            prod *= sum(M[i][j] for j in cols)
        total += (-1) ** len(cols) * prod
    return (-1) ** n * total


def per(M):
    a, b = per_brute(M), per_ryser(M)
    assert a == b
    return a


def delete(M, i):
    return [[M[r][c] for c in range(len(M)) if c != i] for r in range(len(M)) if r != i]


assert A == A_LEAN, "Lean matrix Az differs from X X^T"
perA = per(A)
B = delete(A, 0)
perB = per(B)
pBjj = [per(delete(B, j)) for j in range(7)]
lhs = (A[0][0] * perB) ** 2 + sum(A[0][j + 1] ** 2 * pBjj[j] for j in range(7)) ** 2
rhs = perA ** 2
print("per A =", perA)
print("per B =", perB)
print("per B_jj =", pBjj)
print("LHS - RHS =", lhs - rhs)
assert perA == 1204741248 and perB == 1193136480
assert pBjj[1:] == [38965032, 38965032] + [23155580] * 4
assert lhs - rhs == 1261300962276352 > 0
print("DR-1 check passed: the real Drury inequality fails for A = X X^T.")
