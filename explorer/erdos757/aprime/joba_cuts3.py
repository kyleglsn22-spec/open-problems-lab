"""Job (a), idea-seat on-call 30 requests E1/E2: 3-edge cuts of atoms.

Atoms = near-tight classes (leafless or not) with no bipartition having exactly 1 or 2 crossing edges, both sides
containing an edge. For atoms with slack <= 2 and least cut 3: over all bipartitions with exactly 3 crossing edges,
(side sizes, s(A), s(B), t = tau(H) - tau(A) - tau(B), crossing-edge split pattern, and on the smaller side whether
the attachment points are all forced). So s(H) = s(A) + s(B) + 3 - 9t. E2 adds: does a side contain an induced
slack <= 1 member on 10/12 points or a block?
usage: python3 joba_cuts3.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
from joba_cuts2 import bipartitions, tau, slack

st = collections.Counter(); ex = {}
for n, E, s, q8 in all_classes():
    if s > 2 or q8: continue
    has12 = any(True for F in itertools.combinations(E, 2) for _ in bipartitions(n, E, F, 2)) or \
            any(True for F in itertools.combinations(E, 1) for _ in bipartitions(n, E, F, 1))
    if has12: continue
    tH = n - alpha(n, list(E)); seen = set(); found = False
    for F in itertools.combinations(E, 3):
        for A, B, cross in bipartitions(n, E, F, 3):
            key0 = frozenset(A) if min(A) == 0 else frozenset(B)
            if key0 in seen: continue
            seen.add(key0); found = True
            if len(A) > len(B): A, B = B, A
            A, B = sorted(A), sorted(B)
            t = tH - tau(A, E) - tau(B, E)
            pat = tuple(sorted(len(set(e) & set(A)) for e in cross))
            att = {v for e in cross for v in e if v in A}
            tA = tau(A, E); forcedA = all(tau(A, E, [(v,)]) > tA for v in att)
            key = (s, n, len(A), len(B), slack(A, E), slack(B, E), t, pat, forcedA)
            st[key] += 1; ex.setdefault(key, (n, E, A))
    if not found: st[(s, n, 'least cut > 3')] += 1
print("(slack H, n, |A|, |B|, s(A), s(B), t, #points of each crossing edge on the smaller side A, A's attachment points all forced) -> count")
for k, v in sorted(st.items(), key=str): print("   ", k, v)
