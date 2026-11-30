"""Brute-force cross-check for HE-1 (Heinig's near-square question, n = 7), independent of the Lean code.

H1 (reading R1): C_7^2 minus the cycle edges {0,1}, {2,3}.
H2 (reading R2): C_7^2 minus the square edges {0,2}, {4,6} (every other edge along Q = 0,2,4,6,1,3,5).
G7: K_{4,3} on {0,1,2,3} | {4,5,6} plus the matching {0,1}, {2,3}.
Checks: both H have 3 vertices of degree 4 and 4 of degree 3 (12 edges), the degree-4 vertices are consecutive
on the respective periphery, G7 is 4-regular, and no relabelling maps H1 or H2 into G7.
"""
from collections import Counter
from itertools import permutations

n, s = 7, 3
sq = {frozenset({i, (i + d) % n}) for i in range(n) for d in (1, 2)}
D1 = {frozenset({2 * j, 2 * j + 1}) for j in range(s - 1)}
Q = [(2 * k) % n for k in range(n)]
D2 = {frozenset({Q[k], Q[(k + 1) % n]}) for k in range(0, 2 * s - 3, 2)}
G = {frozenset({a, b}) for a in range(4) for b in range(4, 7)} | {frozenset({0, 1}), frozenset({2, 3})}
assert all(d == 4 for d in Counter(v for e in G for v in e).values())
for name, H, per in (("H1", sq - D1, list(range(n))), ("H2", sq - D2, Q)):
    deg = Counter(v for e in H for v in e)
    four = [v for v in range(n) if deg[v] == 4]
    pos = sorted(per.index(v) for v in four)
    assert len(H) == 12 and len(four) == 3 and (pos[2] - pos[0] == 2 or set(pos) in ({0, 1, 6}, {0, 5, 6}))
    emb = sum(all(frozenset({p[a], p[b]}) in G for a, b in map(tuple, H)) for p in permutations(range(n)))
    print(name, "deleted", sorted(map(sorted, sq - H)), "degree-4 vertices", four, "embeddings into G7:", emb)
    assert emb == 0
print("OK: G7 has minimum degree 4 = ceil(7/2) and no spanning copy of H1 or H2")
