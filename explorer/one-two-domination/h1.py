#!/usr/bin/env python3
"""H(1) of Knor-Sedlar-Skrekovski (arXiv:2608.17851, Definition 5, k = 1).

Vertex order: a1 a2 | u0^1 u0^2 u0^3 | u1^1 u1^2 u1^3 m1 | u2^1 u2^2 u2^3 v1 v2 v3 | z1 z2 z3 b1 b2
Computes gamma_{1,2} and c_ind by brute force and DFS node counts for the
nested kernel searches used in Lab/OneTwoDomination.
"""
import itertools
names = "a1 a2 u01 u02 u03 u11 u12 u13 m1 u21 u22 u23 v1 v2 v3 z1 z2 z3 b1 b2".split()
ix = {s: i for i, s in enumerate(names)}
E = []
def e(a, b): E.append((ix[a], ix[b]))
for a in ["a1", "a2"]:
    for u in ["u01", "u02", "u03"]: e(a, u)
for s in "123":
    e("u0" + s, "u1" + s); e("m1", "u1" + s); e("u1" + s, "u2" + s)
e("u21", "u22"); e("u21", "v1"); e("u22", "v1")
e("u23", "v2"); e("u23", "v3"); e("v2", "v3")
for b in ["b1", "b2"]:
    for z in ["z1", "z2", "z3"]: e(b, z)
e("v1", "z1"); e("v2", "z2"); e("v3", "z3")
n = 20
N = [set() for _ in range(n)]
for a, b in E:
    N[a].add(b); N[b].add(a)
assert all(len(x) == 3 for x in N) and len(E) == 30

def is12(S):
    return all((v in S and len(N[v] & S) >= 2) or (v not in S and N[v] & S) for v in range(n))

def ind2(R):
    return all(len(N[v] & R) == 2 for v in R)

if __name__ == "__main__":
    g = min(k for k in range(n + 1) if any(is12(set(c)) for c in itertools.combinations(range(n), k)))
    best = max(len(R) for k in range(n + 1) for R in map(set, itertools.combinations(range(n), k)) if ind2(R))
    print("gamma12 =", g, " c_ind =", best)
    R = next(set(c) for c in itertools.combinations(range(n), best) if ind2(set(c)))
    print("witness induced 2-regular:", sorted(R), [names[i] for i in sorted(R)])
    S = next(set(c) for c in itertools.combinations(range(n), g) if is12(set(c)))
    print("witness (1,2)-dom:", sorted(S))
    print("edges:", E)
