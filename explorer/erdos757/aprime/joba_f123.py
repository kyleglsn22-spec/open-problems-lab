"""On-call 31 checks F1-F3: all-degree-2 edges xyz in blocks and slack <= 1 atoms (no 1- or 2-edge cut).
For each edge xyz whose points all have degree 2: outside pairs P_x, P_y, P_z (the other two points of the
second edge at x, y, z). B = H - {x,y,z}. Record whether the three pairs share a common point y0 (star),
d_H(y0), d_B(y0), y0 forced in B, s(B), t = tau(H) - tau(B); F3: outer points a, b, c (third points of the pencil
edges) pairwise co-edged? and their degrees.  F2: classes with no all-degree-2 edge.
usage: python3 joba_f123.py"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_cuts2 import bipartitions, tau, slack
F1 = collections.Counter(); F2 = collections.Counter(); F3 = collections.Counter(); ex = {}
for n, E, s, q8 in all_classes():
    if s > 1 or q8: continue
    if s == 1 and any(True for k in (1, 2) for F in itertools.combinations(E, k) for _ in bipartitions(n, E, F, k)): continue
    if len({v for e in E for v in e}) < n: continue
    deg = collections.Counter(v for e in E for v in e)
    inc = collections.defaultdict(list)
    for e in E:
        for v in e: inc[v].append(e)
    tH = tau(range(n), E); cnt = 0
    for e in E:
        if any(deg[v] != 2 for v in e): continue
        cnt += 1
        pairs = []
        for v in e:
            f = [g for g in inc[v] if g != e][0]; pairs.append(set(f) - {v})
        Bp = [v for v in range(n) if v not in e]
        sB = slack(Bp, E); tB = tau(Bp, E); t = tH - tB
        common = pairs[0] & pairs[1] & pairs[2]
        if common:
            y0 = common.pop(); dB = deg[y0] - 3
            forced = tau(Bp, E, [(y0,)]) > tB
            key = ('class', s, n, 'star', 'd_H(y0)', deg[y0], 'd_B(y0)', dB, 'y0 forced in B', forced, 's(B)', sB, 't', t)
            outer = [ (P - {y0}).pop() for P in pairs ]
            co = sum(1 for a, b in itertools.combinations(outer, 2) if any(a in g and b in g for g in E))
            F3[(s, n, 'outer pairs co-edged', co, 'outer degrees', tuple(sorted(deg[a] for a in outer)))] += 1
        else:
            key = ('class', s, n, 'NON-star', 's(B)', sB, 't', t, 'pair overlaps', tuple(sorted(len(a & b) for a, b in itertools.combinations(pairs, 2))))
            ex.setdefault(key, (n, E, e))
        F1[key] += 1
    F2[(s, n, 'has all-deg-2 edge' if cnt else 'NO all-deg-2 edge')] += 1
print("F1 (per edge):"); [print("   ", k, v) for k, v in sorted(F1.items(), key=str)]
print("F2 (per class):"); [print("   ", k, v) for k, v in sorted(F2.items(), key=str)]
print("F3 (per star edge):"); [print("   ", k, v) for k, v in sorted(F3.items(), key=str)]
print("non-star examples:"); [print("   ", k, v) for k, v in ex.items()]
