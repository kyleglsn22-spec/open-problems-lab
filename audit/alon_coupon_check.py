#!/usr/bin/env python3
"""Independent check of ALON-1: cc(C4 ⊔ C5) > cc(3K3) (Deng–Wang, arXiv:2611.11345v1, eq. (21)).

Unlike the Lean proof (first-step recursion with self-loops divided out), this script builds the
full Markov chain on covered sets, including the self-loop probabilities, and solves
(I - P) E = 1 exactly by Gaussian elimination over the rationals. A Monte Carlo run of the
process itself is printed as a sanity check.
"""
from fractions import Fraction as F
import random

n = 9


def cyc(vs):
    return [(vs[i], vs[(i + 1) % len(vs)]) for i in range(len(vs))]


C45 = cyc([0, 1, 2, 3]) + cyc([4, 5, 6, 7, 8])
K3 = [(a, b) for blk in range(3) for a in range(3 * blk, 3 * blk + 3)
      for b in range(a + 1, 3 * blk + 3)]


def nbrs(edges):
    N = [set() for _ in range(n)]
    for a, b in edges:
        N[a].add(b)
        N[b].add(a)
    return N


def exact_cc(edges):
    N = nbrs(edges)
    states = list(range(1 << n))
    full = (1 << n) - 1
    trans = [i for i in states if i != full]       # transient states
    idx = {s: k for k, s in enumerate(trans)}
    m = len(trans)
    A = [[F(0)] * m + [F(1)] for _ in range(m)]   # augmented (I - P | 1)
    for s in trans:
        r = idx[s]
        A[r][r] += 1
        for v in range(n):                         # sample v with prob 1/n
            unc = [u for u in N[v] if not (s >> u) & 1]
            if not unc:
                A[r][r] -= F(1, n)                 # self-loop
                continue
            for u in unc:
                t = s | (1 << u)
                if t != full:
                    A[r][idx[t]] -= F(1, n * len(unc))
    # Gaussian elimination
    for c in range(m):
        p = next(r for r in range(c, m) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return A[idx[0]][m]


def simulate(edges, trials=20000, seed=1):
    N = [sorted(x) for x in nbrs(edges)]
    rng = random.Random(seed)
    total = 0
    for _ in range(trials):
        cov = [False] * n
        left, t = n, 0
        while left:
            t += 1
            v = rng.randrange(n)
            unc = [u for u in N[v] if not cov[u]]
            if unc:
                cov[rng.choice(unc)] = True
                left -= 1
        total += t
    return total / trials


a, b = exact_cc(K3), exact_cc(C45)
print("cc(3K3)     =", a, "≈", float(a), " simulated ≈", simulate(K3))
print("cc(C4 ⊔ C5) =", b, "≈", float(b), " simulated ≈", simulate(C45))
assert a == F(11167019, 705600) and b == F(1083500084269, 67212633600)
assert b > a
print("cc(C4 ⊔ C5) > cc(3K3)  =>  Alon's conjecture is FALSE (d = 2, n = 9)")
