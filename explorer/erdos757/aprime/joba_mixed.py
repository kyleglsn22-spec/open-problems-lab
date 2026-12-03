"""Job (a), idea-seat on-call 30 request E3: in mixed 2-cuts (h1 = {p1} + P1 with P1 on side R, h2 = Q2 + {r2} with Q2
on side K) of near-tight classes with slack <= 2: does p1 ever lie in Q2, or r2 in P1, and is {p1} + Q2 ever an edge?
usage: python3 joba_mixed.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_cuts2 import bipartitions

st = collections.Counter()
for n, E, s, q8 in all_classes():
    if s > 2: continue
    for F in itertools.combinations(E, 2):
        for A, B, cross in bipartitions(n, E, F):
            pat = tuple(len(set(e) & A) for e in cross)
            if pat not in ((1, 2), (2, 1)): continue
            h1, h2 = (cross[0], cross[1]) if pat == (1, 2) else (cross[1], cross[0])
            K = A; p1 = (set(h1) & K).pop(); Q2 = set(h2) & K; P1 = set(h1) - K; r2 = (set(h2) - K).pop()
            st[(s, q8, 'mixed')] += 1
            st[(s, q8, 'p1 in Q2')] += p1 in Q2
            st[(s, q8, 'r2 in P1')] += r2 in P1
            st[(s, q8, '{p1}+Q2 is an edge')] += (p1 not in Q2 and any(set(e) == Q2 | {p1} for e in E))
print(sorted(st.items()))
