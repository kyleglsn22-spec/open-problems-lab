#!/usr/bin/env python3
"""Independent check of GMM-1 (arXiv:2611.07924, Thm 1.3): G_{5,4} = C5[K4] on 20 vertices.

1. w(G, 20): search over all partitions of the 20 vertices into cliques, by a different route from
   the Lean proof: list every clique of G explicitly, then recursively cover the smallest uncovered
   vertex by a clique whose smallest vertex it is, tracking the least product of C(20, |Q|)
   (branch-and-bound prunes products that are already too large).
2. The upper-bound lists L(v) = B_i ∪ B_{i+1} are admissible and their union has 50 colours.
3. C(50, 20) < C(20, 8)^2 C(20, 4).
"""
from math import comb
from itertools import combinations

n = 20
cls = [v // 4 for v in range(n)]


def adj(u, v):
    return u != v and (cls[u] == cls[v] or (cls[u] - cls[v]) % 5 in (1, 4))


# all cliques (as bitmasks): a clique lies inside V_i ∪ V_{i+1} for some i
cliques = set()
for i in range(5):
    vs = [v for v in range(n) if cls[v] in (i, (i + 1) % 5)]
    for r in range(1, len(vs) + 1):
        for c in combinations(vs, r):
            if all(adj(a, b) for a, b in combinations(c, 2)):
                cliques.add(sum(1 << x for x in c))
cliques = sorted(cliques)
print("cliques:", len(cliques), "max size:", max(bin(c).count("1") for c in cliques))
# sanity: brute-force check that no clique meets three classes
for c in combinations(range(5), 3):
    assert not all((a - b) % 5 in (1, 4) for a, b in combinations(c, 2))

by_low = {v: [c for c in cliques if c & -c == 1 << v] for v in range(n)}
best = [comb(20, 8) ** 2 * comb(20, 4) + 1]


def search(covered, prod):
    if prod >= best[0]:
        return
    if covered == (1 << n) - 1:
        best[0] = prod
        return
    v = (~covered & -~covered).bit_length() - 1
    for c in by_low[v]:
        if not c & covered:
            search(covered | c, prod * comb(20, bin(c).count("1")))


# by_low[v] holds the cliques whose smallest vertex is v; the smallest uncovered vertex must be
# the smallest vertex of the clique that covers it, so this enumerates every clique partition.
search(0, 1)
w = best[0]
print("w(G54, 20) =", w)
assert w == comb(20, 8) ** 2 * comb(20, 4) == 76882596160500

blk = [set(range(10 * i, 10 * i + 10)) for i in range(5)]
L = [blk[cls[v]] | blk[(cls[v] + 1) % 5] for v in range(n)]
assert all(len(x) == 20 for x in L)
assert all(not (L[u] & L[v]) for u in range(n) for v in range(n) if u != v and not adj(u, v))
assert len(set().union(*L)) == 50
print("C(50,20) =", comb(50, 20), "< w:", comb(50, 20) < w)
assert comb(50, 20) < w
print("GMM-1 check passed")
