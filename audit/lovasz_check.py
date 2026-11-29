#!/usr/bin/env python3
"""Independent check of LOV-1: the line hypergraph of GP(11, 2) refutes Lovász's conjecture (r = 3).

Abiad, Garbe, Povill, Spiegel, arXiv:2506.21286 (family GP(5k + 11, 2), k = 0).
Checks, without using the Lean candidate list:
1. GP(11, 2) is cubic and 3-edge-colourable (so its line hypergraph is 3-partite 3-uniform);
2. alpha(GP(11, 2)) = 8 by a branch-and-bound maximum independent set search;
3. for every pair of edges (equal or distinct), alpha(G - endpoints) is still 8, again by
   branch and bound; since nu(L - S) = alpha(G - endpoints of S), no set S of at most 2 vertices
   of L lowers the matching number;
4. nu(L) = alpha, via the check that two stars are disjoint exactly when their centres are
   non-adjacent.
"""
from itertools import combinations

n = 11
E = []
for j in range(n):
    E += [(j, (j + 1) % n), (n + j, n + (j + 2) % n), (j, n + j)]
V = range(2 * n)
adj = {v: set() for v in V}
for a, b in E:
    adj[a].add(b)
    adj[b].add(a)
assert len(set(map(frozenset, E))) == 33 and all(len(adj[v]) == 3 for v in V)


def alpha(allowed):
    best = 0

    def rec(cand, size):
        nonlocal best
        if size + len(cand) <= best:
            return
        if not cand:
            best = max(best, size)
            return
        v = min(cand)
        rec(cand - {v} - adj[v], size + 1)
        rec(cand - {v}, size)

    rec(frozenset(allowed), 0)
    return best


a = alpha(V)
print("alpha(GP(11,2)) =", a)
assert a == 8

# 3-edge-colouring by backtracking
col = {}


def bt(k):
    if k == len(E):
        return True
    for c in range(3):
        if all(col.get(j) != c for j in range(k) if set(E[j]) & set(E[k])):
            col[k] = c
            if bt(k + 1):
                return True
            del col[k]
    return False


assert bt(0)
print("Tait colouring found")

worst = min(alpha(set(V) - set(E[i]) - set(E[j])) for i in range(33) for j in range(i, 33))
print("min over edge pairs of alpha(G - endpoints) =", worst)
assert worst == 8

# matching number of the line hypergraph directly: disjoint stars
stars = [frozenset(k for k, e in enumerate(E) if v in e) for v in V]
nu = alpha(V)  # stars at u, v are disjoint iff u, v non-adjacent (distinct)
assert all((not (stars[u] & stars[v])) == (v not in adj[u]) for u, v in combinations(V, 2))
print("nu(L) = alpha =", nu)
print("LOV-1 check passed")
