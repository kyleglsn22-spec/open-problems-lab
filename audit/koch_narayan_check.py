#!/usr/bin/env python3
"""Independent check of KN-1: the graph G13 refutes Koch–Narayan Conjecture 1 (arXiv:2511.01719v1).

G13 is bipartite, has no isolated vertices, domination number 4, a unique minimum dominating set
{0, 1, 8, 9}, and 22 edges, while m(13, 4) = 21 under both readings of Phi.
"""
from itertools import combinations

# Same 22 edges as Demonstrandum's certificate_13_4.json (graph6 L??CA?oBDwN_~?).
E = [(0, 6), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (0, 10), (2, 10), (3, 10), (4, 10),
     (5, 10), (1, 11), (2, 11), (3, 11), (4, 11), (5, 11), (0, 12), (1, 12), (2, 12), (3, 12),
     (4, 12), (5, 12)]
n = 13
N = [set() for _ in range(n)]
for a, b in E:
    assert a != b and b not in N[a]
    N[a].add(b)
    N[b].add(a)

assert all((a < 6) != (b < 6) for a, b in E), "not bipartite with sides {0..5}, {6..12}"
assert all(N[v] for v in range(n)), "isolated vertex"


def dom(S):
    return all(v in S or N[v] & S for v in range(n))


g = next(k for k in range(n + 1) if any(dom(set(S)) for S in combinations(range(n), k)))
mds = [S for S in combinations(range(n), g) if dom(set(S))]
print(f"n = {n}, edges = {len(E)}, gamma = {g}, minimum dominating sets = {mds}")
assert g == 4 and mds == [(0, 1, 8, 9)]


def m(nn, gg, literal):
    c, f = (gg + 1) // 2, gg // 2
    phi = max(0, nn - 3 * gg - 2 * c - f + 1) if literal else max(0, nn - 3 * gg - (2 * c - f + 1))
    return (2 * gg + 2 * c * f + min(nn - 3 * gg, 2 * c - f + 1) * (2 * c + 1)
            + sum((2 * c + 1) + (i + 1) // 2 for i in range(1, phi + 1)))


assert m(13, 4, True) == m(13, 4, False) == 21
assert 2 <= g and n >= 3 * g
print(f"s(G) = {len(E)} > m(13, 4) = 21 (both Phi readings)  =>  Conjecture 1 is FALSE")
