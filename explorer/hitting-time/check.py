#!/usr/bin/env python3
"""HT-1 cross-check: hitting time index HT(G) = sum_{i<j} max(E_i T_j, E_j T_i).

Exact rational arithmetic (fractions). Checks HT(L(6,4)) = 224 and HT(P_6) = 223, prints the
hitting-time tables used in Lab/HittingTime/Main.lean, and scans every labelled graph on n <= 6
vertices to confirm that the path is the maximizer for n <= 5 and to list the connected 6-vertex
graphs that beat P_6 (up to isomorphism, by degree sequence and HT value).
"""
from fractions import Fraction as F
from itertools import combinations


def hitting_times(n, adj):
    H = {}
    for j in range(n):
        idx = [i for i in range(n) if i != j]
        m = len(idx)
        A = [[F(0)] * (m + 1) for _ in range(m)]
        for r, i in enumerate(idx):
            d = len(adj[i])
            A[r][r] += 1
            A[r][m] = F(1)
            for k in adj[i]:
                if k != j:
                    A[r][idx.index(k)] -= F(1, d)
        for c in range(m):
            p = next(r for r in range(c, m) if A[r][c] != 0)
            A[c], A[p] = A[p], A[c]
            pv = A[c][c]
            A[c] = [x / pv for x in A[c]]
            for r in range(m):
                if r != c and A[r][c] != 0:
                    f = A[r][c]
                    A[r] = [a - f * b for a, b in zip(A[r], A[c])]
        for r, i in enumerate(idx):
            H[i, j] = A[r][m]
        H[j, j] = F(0)
    return H


def adjacency(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    return adj


def connected(n, adj):
    seen, stack = {0}, [0]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in seen:
                seen.add(v)
                stack.append(v)
    return len(seen) == n


def ht(n, edges):
    H = hitting_times(n, adjacency(n, edges))
    return sum(max(H[i, j], H[j, i]) for i in range(n) for j in range(i + 1, n)), H


def path(n):
    return [(i, i + 1) for i in range(n - 1)]


def main():
    lol = [(a, b) for a, b in combinations(range(4), 2)] + [(3, 4), (4, 5)]
    hl, Hl = ht(6, lol)
    hp, Hp = ht(6, path(6))
    assert hl == 224 and hp == 223, (hl, hp)
    for name, H in (("tL", Hl), ("tP", Hp)):
        assert all(v.denominator == 1 for v in H.values())
        print(name, [[int(H[i, j]) for j in range(6)] for i in range(6)])
    print("HT(L(6,4)) = 224, HT(P_6) = 223: OK")
    for n in range(2, 7):
        pairs = list(combinations(range(n), 2))
        best = ht(n, path(n))[0]
        beaters = set()
        for mask in range(1 << len(pairs)):
            edges = [pairs[t] for t in range(len(pairs)) if mask >> t & 1]
            adj = adjacency(n, edges)
            if not connected(n, adj):
                continue
            v = ht(n, edges)[0]
            if v > best:
                beaters.add((tuple(sorted(len(a) for a in adj)), v))
        print(f"n={n}: HT(P_n) = {best}; connected graphs beating it: {sorted(beaters)}")
        if n <= 5:
            assert not beaters


if __name__ == "__main__":
    main()
