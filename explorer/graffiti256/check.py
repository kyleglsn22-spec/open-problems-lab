#!/usr/bin/env python3
"""Independent check of Newton's 14-vertex counterexample to Graffiti.pc Conjecture 256.

Conjecture 256 (Written on the Wall II): for connected G,
    gamma_t(G) >= 2 |N(A)| / max_{xy in E} |N(x) u N(y)|,   A = minimum-degree vertices.
Labels: x_i = i (0..10), u = 11, w = 12, v = 13.
"""
from itertools import combinations

n = 14
E = {frozenset((i, (i + 1) % 11)) for i in range(11)}
E |= {frozenset(e) for e in [(11, 12), (12, 13), (12, 0)]}
E |= {frozenset((11, i)) for i in range(1, 6)} | {frozenset((13, i)) for i in range(6, 11)}
N = {v: {u for u in range(n) if frozenset((u, v)) in E} for v in range(n)}
assert len(E) == 24

# connected
seen, todo = {0}, [0]
while todo:
    x = todo.pop()
    for y in N[x] - seen:
        seen.add(y); todo.append(y)
assert len(seen) == n

delta = min(len(N[v]) for v in range(n))
A = {v for v in range(n) if len(N[v]) == delta}
NA = set().union(*(N[a] for a in A))
M = max(len(N[x] | N[y]) for x, y in map(tuple, E))
M2 = max(len((N[x] | N[y]) - {x, y}) for x, y in map(tuple, E))


def gamma_t():
    for k in range(1, n + 1):
        for D in combinations(range(n), k):
            if all(N[v] & set(D) for v in range(n)):
                return k


g = gamma_t()
print(f"delta={delta} |A|={len(A)} |N(A)|={len(NA)} M={M} M_noendpoints={M2} gamma_t={g}")
assert (delta, len(NA), M, M2, g) == (3, 14, 9, 7, 3)
assert g * M < 2 * len(NA) and g * M2 < 2 * len(NA)
print("Conjecture 256 fails on G*: 3*9 = 27 < 28 = 2|N(A)|")
