"""CONJB.md Lemma CI data: for each tight Q8 leaf case of class C (d(a) = d(b) = 2), L = H - {u,a,b}, X = gadget points,
H+ = L + X. Computes the hull S0 (smallest tight set of L containing X), circuit degrees in H+[S0], number of doors
(circuit-degree 2), edges leaving S0 and whether they all sit at doors. usage: python3 conjb_circuit775.py (minutes)
"""
import collections, gzip, os, sys
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__))


def hull(V, E, X):
    rest = [v for v in V if v not in X]
    for j in range(len(rest) + 1):
        for add in combinations(rest, j):
            S = set(X) | set(add)
            if sum(1 for e in E if set(e) <= S) == len(S) - 2: return S


seen = set(); st = collections.Counter()
for line in gzip.open(os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz'), 'rt'):
    if not line.startswith('CLASS'): continue
    head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
    E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
    if (n, E) in seen or 3 * n + m - 9 * t != 0: continue
    seen.add((n, E))
    deg = collections.Counter(v for e in E for v in e)
    for u in [v for v in range(n) if deg[v] == 1]:
        e = [f for f in E if u in f][0]; a, b = [x for x in e if x != u]
        if deg[a] != 2 or deg[b] != 2: continue
        ea = [f for f in E if a in f and f != e][0]; eb = [f for f in E if b in f and f != e][0]
        X = (set(ea) | set(eb)) - {a, b}
        EL = [f for f in E if not set(f) & {u, a, b}]; V = sorted(set(range(n)) - {u, a, b})
        S = hull(V, EL, X); Hp = EL + [tuple(sorted(X))]
        C = [f for f in Hp if set(f) <= S]; cd = collections.Counter(v for f in C for v in f)
        outE = [f for f in Hp if set(f) & S and not set(f) <= S]
        od = collections.Counter(v for f in outE for v in f if v in S)
        doors = [v for v in S if cd[v] == 2]
        st[(len(S), len(C), tuple(sorted(collections.Counter(cd.values()).items())), len(doors), len(outE),
            all(v in doors for v in od), max(od.values(), default=0))] += 1
for k, v in sorted(st.items()):
    print(v, "|S0|=%d circuit edges=%d circuit-degree counts=%s doors=%d edges leaving S0=%d all at doors=%s "
             "max leaving edges per point=%d" % k)
print("TOTAL", sum(st.values()))
