#!/usr/bin/env python3
"""Check the 9-point example X9 (library-free): linear, 3-uniform, F7-free (5-edge template of this lab),
no nonempty 3-regular sub-hypergraph, tau = 4 by brute force, and 4n + 3m = 15 tau.
Also checks that X9 minus vertex 8 is the 8-point leaf graph with tau = 3 (slack 2)."""
import itertools
X9 = [(0, 1, 2), (1, 3, 4), (1, 5, 6), (3, 5, 2), (4, 6, 7), (8, 0, 7), (8, 3, 6), (8, 4, 5)]
def tau(E):
    V = sorted({v for e in E for v in e})
    for k in range(len(V) + 1):
        for T in itertools.combinations(V, k):
            if all(set(T) & set(e) for e in E): return k
def linear(E): return all(len(set(a) & set(b)) <= 1 for a, b in itertools.combinations(E, 2))
def f7free(E):
    S = {frozenset(e) for e in E}
    for c in itertools.permutations({v for e in E for v in e}, 7):
        lines = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
        if all(frozenset(c[i] for i in l) in S for l in lines): return False
    return True
def no3reg(E):
    for k in range(1, len(E) + 1):
        for F in itertools.combinations(E, k):
            d = {}
            for e in F:
                for v in e: d[v] = d.get(v, 0) + 1
            if all(x == 3 for x in d.values()): return False
    return True
n, m, t = 9, len(X9), tau(X9)
assert all(len(set(e)) == 3 for e in X9) and linear(X9) and f7free(X9) and no3reg(X9)
print('X9: n =', n, 'm =', m, 'tau =', t, '4n + 3m - 15 tau =', 4 * n + 3 * m - 15 * t)
assert 4 * n + 3 * m == 15 * t
L8 = [e for e in X9 if 8 not in e]
print('X9 - 8: n = 8, m =', len(L8), 'tau =', tau(L8), 'slack =', 4 * 8 + 3 * len(L8) - 15 * tau(L8))
print('degrees of X9:', sorted(sum(v in e for e in X9) for v in range(9)))
