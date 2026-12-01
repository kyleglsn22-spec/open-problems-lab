"""Idea-seat on-call 34, check K3: for each leafless slack-2 atom at 17 points, is the slack explained as
1 + 7 + 3 - 9 across a 3-edge cut (sides of slack 1 and 7, t = 1)?  For the exceptions: all their 3-cut types
(|A|, |B|, s(A), s(B), t).
usage: python3 joba_k3.py"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
from joba_cuts2 import bipartitions, tau, slack
from joba_g1 import cuts, leafless
st = collections.Counter(); exc = collections.Counter(); ex = []
for n, E, s, q8 in all_classes():
    if s != 2 or n != 17 or q8 or not leafless(n, E) or cuts(n, E): continue
    tH = n - alpha(n, list(E)); types = set()
    for F in itertools.combinations(E, 3):
        for A, B, cross in bipartitions(n, E, F, 3):
            A, B = sorted(A), sorted(B)
            if len(A) > len(B): A, B = B, A
            types.add((len(A), len(B), slack(A, E), slack(B, E), tH - tau(A, E) - tau(B, E)))
    ok = any(sorted((t[2], t[3])) == [1, 7] and t[4] == 1 for t in types)
    st['1+7+3-9 cut' if ok else ('no 3-cut' if not types else 'EXCEPTION')] += 1
    if not ok and types:
        exc[tuple(sorted(types))] += 1
        if len(ex) < 5: ex.append(E)
print("leafless slack-2 atoms at 17 points:", dict(st))
print("exception 3-cut type sets (|A|, |B|, s(A), s(B), t):"); [print("   ", k, v) for k, v in exc.most_common()]
print("examples:"); [print("   ", E) for E in ex]
