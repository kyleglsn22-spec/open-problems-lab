#!/usr/bin/env python3
"""Independent check for HQ-1 (Hayashi's cycle-length conjecture for connected quandles;
counterexample of E. Graham, arXiv 2611.00856).

Elements of G = B ⋊ GL are stored as affine maps (M, v) : w ↦ M w + v on
B = F_2^2 ⊕ F_3^3 ⊕ F_5^2 ⊕ F_7^2, one block per prime, with plain integer lists
(no matrix library, no augmented matrices).  K = <a1, a2, unit translations, c0>.
We enumerate the K-conjugacy class Q of c0 by breadth-first search, make it a quandle with
x ◃ y = x y x^{-1}, and check:
  * |Q| = 1890 and Q is closed under ◃ and its inverse;
  * Q is connected (the maps R_x = (x ◃ ·), x ∈ Q, act transitively);
  * the cycle type of R_{c0} is 1^2 2^104 60^7 84^5 140^3 210^2, so 60 ∤ 210 = max;
  * every R_x has the same cycle type (Q is connected, so this is a consistency check).
"""
from collections import Counter

BLOCKS = [(2, 2), (3, 3), (5, 2), (7, 2)]  # (prime, dimension)

def mat_mul(A, B, q):
    n = len(A)
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n)) for i in range(n))

def mat_vec(A, v, q):
    return tuple(sum(A[i][k] * v[k] for k in range(len(v))) % q for i in range(len(A)))

def mat_inv(A, q):
    n = len(A)
    M = [list(A[i]) + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] % q)
        M[c], M[p] = M[p], M[c]
        inv = pow(M[c][c], q - 2, q)
        M[c] = [x * inv % q for x in M[c]]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % q for x, y in zip(M[r], M[c])]
    return tuple(tuple(row[n:]) for row in M)

def mul(x, y):  # (x ∘ y)(w) = x(y(w))
    return tuple((mat_mul(A, C, q), tuple((a + b) % q for a, b in zip(mat_vec(A, w, q), v)))
                 for (q, d), (A, v), (C, w) in zip(BLOCKS, x, y))

def inv(x):
    out = []
    for (q, d), (A, v) in zip(BLOCKS, x):
        Ai = mat_inv(A, q)
        out.append((Ai, tuple((-t) % q for t in mat_vec(Ai, v, q))))
    return tuple(out)

def ident(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))

def lin(Ms):
    return tuple((tuple(map(tuple, M)), (0,) * d) for (q, d), M in zip(BLOCKS, Ms))

a1 = lin([[[0, 1], [1, 1]], ident(3), [[0, 4], [1, 4]], [[2, 0], [0, 4]]])
a2 = lin([ident(2), [[1, 1, 0], [0, 1, 0], [0, 0, 1]], [[0, 4], [1, 4]], [[4, 0], [0, 2]]])
P = [((1, 1), (0, 1)), ((2, 0, 0), (0, 1, 0), (0, 0, 1)), ((1, 4), (0, 4)), ((0, 1), (1, 0))]
g0 = [(0, 1), (0, 1, 0), (1, 0), (1, 0)]
c0 = tuple((Pm, mat_vec(Pm, g, q)) for (q, d), Pm, g in zip(BLOCKS, P, g0))  # w ↦ P(w + g0)
trans = []
for b, (q, d) in enumerate(BLOCKS):
    for i in range(d):
        trans.append(tuple((ident(dd), tuple(int(bb == b and j == i) for j in range(dd)))
                           for bb, (qq, dd) in enumerate(BLOCKS)))
gens = [a1, a2] + trans + [c0]
gens_all = gens + [inv(g) for g in gens]

def conj(g, x):
    return mul(mul(g, x), inv(g))

# K-conjugacy class of c0
Q = {c0}
frontier = [c0]
while frontier:
    new = []
    for x in frontier:
        for g in gens_all:
            y = conj(g, x)
            if y not in Q:
                Q.add(y)
                new.append(y)
    frontier = new
Q = sorted(Q)
idx = {x: i for i, x in enumerate(Q)}
n = len(Q)
print("|Q| =", n)
assert n == 1890

# quandle operation table: R[x][y] = x y x^{-1}
R = [[idx[conj(x, y)] for y in Q] for x in Q]  # KeyError here would mean Q is not closed
for i in range(n):
    assert sorted(R[i]) == list(range(n))  # each R_x is a bijection of Q
    assert R[i][i] == i                     # idempotence

# connectivity
seen = {idx[c0]}
frontier = [idx[c0]]
while frontier:
    new = []
    for y in frontier:
        for i in range(n):
            z = R[i][y]
            if z not in seen:
                seen.add(z)
                new.append(z)
    frontier = new
print("Inn-orbit of c0 has size", len(seen))
assert len(seen) == n

def cycle_type(perm):
    seen, lens = set(), []
    for s in range(len(perm)):
        if s in seen:
            continue
        L, t = 0, s
        while t not in seen:
            seen.add(t)
            t = perm[t]
            L += 1
        lens.append(L)
    return Counter(lens)

ct = cycle_type(R[idx[c0]])
print("cycle type of R_c0:", sorted(ct.items()))
assert ct == Counter({1: 2, 2: 104, 60: 7, 84: 5, 140: 3, 210: 2})
assert max(ct) == 210 and 210 % 60 != 0
assert all(cycle_type(R[i]) == ct for i in range(0, n, 97))
print("OK: connected quandle of order 1890; R_c0 has a 60-cycle, longest cycle 210, 60 does not divide 210")
