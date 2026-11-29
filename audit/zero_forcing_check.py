#!/usr/bin/env python3
"""Independent check of TXG-9: the graph G14 refutes TxGraffiti-Davila Conjecture 9.

Conjecture 9 (Davila, arXiv:2406.19231v2): if G is connected, cubic and diamond-free, then
Z(G) <= gamma(G) + 2.  G14 (two K_{3,3}'s, one edge subdivided in each, subdivision vertices
joined) is connected, cubic, triangle-free, with gamma = 4 and Z = 7.

This script does not use the fort argument of the Lean proof: it runs the zero forcing
process directly on every vertex subset.
"""
from itertools import combinations

# Same 21 edges, label for label, as Demonstrandum's certificate_g14.json.
E = [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (0, 6), (3, 6),
     (7, 11), (7, 12), (8, 10), (8, 11), (8, 12), (9, 10), (9, 11), (9, 12), (7, 13),
     (10, 13), (6, 13)]
n = 14
N = [set() for _ in range(n)]
for a, b in E:
    assert a != b and b not in N[a]
    N[a].add(b)
    N[b].add(a)

# cubic
assert all(len(N[v]) == 3 for v in range(n)), "not cubic"
# connected
seen, stack = {0}, [0]
while stack:
    v = stack.pop()
    for w in N[v] - seen:
        seen.add(w)
        stack.append(w)
assert len(seen) == n, "not connected"
# triangle-free, hence no diamond (K4 minus an edge) even as a non-induced subgraph
assert not any(N[a] & N[b] for a, b in E), "has a triangle"


def closure(S):
    blue = set(S)
    changed = True
    while changed:
        changed = False
        for v in list(blue):
            white = N[v] - blue
            if len(white) == 1:
                blue |= white
                changed = True
    return blue


def zf(S):
    return len(closure(S)) == n


def dom(S):
    return all(v in S or N[v] & set(S) for v in range(n))


Z = next(k for k in range(n + 1) if any(zf(S) for S in combinations(range(n), k)))
g = next(k for k in range(n + 1) if any(dom(S) for S in combinations(range(n), k)))
assert zf({0, 1, 3, 4, 7, 8, 11}) and dom({0, 3, 7, 10})
print(f"n = {n}, m = {len(E)}, cubic, connected, triangle-free")
print(f"gamma = {g}, Z = {Z}")
assert (g, Z) == (4, 7)

# Cross-check the 28 forts used in the Lean proof: each is a fort, each is hit by every
# zero forcing set, and the minimum hitting set has size 7.
forts = [{1, 2}, {0, 1, 3, 4}, {0, 2, 3, 4}, {0, 1, 3, 5}, {0, 2, 3, 5}, {4, 5}, {8, 9},
         {7, 8, 10, 11}, {7, 9, 10, 11}, {7, 8, 10, 12}, {7, 9, 10, 12}, {11, 12}]
for p in ({0, 1}, {0, 2}, {3, 4}, {3, 5}):
    for q in ({7, 8}, {7, 9}, {10, 11}, {10, 12}):
        forts.append(p | {6} | q | {13})
assert len(forts) == 28
for F in forts:
    assert F and all(len(N[u] & F) != 1 for u in range(n) if u not in F), F
hit = min(k for k in range(n + 1)
          if any(all(F & set(S) for F in forts) for S in combinations(range(n), k)))
assert hit == 7
print("28 forts verified; minimum hitting set = 7")
print(f"Z = {Z} > gamma + 2 = {g + 2}  =>  Conjecture 9 is FALSE")
