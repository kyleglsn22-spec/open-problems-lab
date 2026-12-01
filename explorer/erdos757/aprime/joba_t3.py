"""Idea-seat on-call 37, check T3: in the 9 blocks (and leafless slack-1 atoms), shrink each degree-2 point v:
MIX-slack of M/v and whether some minimum transversal avoids v (then slack(M/v) = slack(M) + 1).
usage: python3 joba_t3.py"""
import collections, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
from joba_g1 import cuts, leafless
WT = {3: 1, 2: 3, 1: 6}
st = collections.Counter()
for n, E, s, q8 in all_classes():
    if s > 1 or q8 or not leafless(n, E) or (s == 1 and cuts(n, E)): continue
    d = collections.Counter(v for e in E for v in e); tau = n - alpha(n, list(E))
    for v in range(n):
        if d[v] != 2: continue
        V = [u for u in range(n) if u != v]; idx = {u: i for i, u in enumerate(V)}
        Es = [tuple(idx[u] for u in e if u != v) for e in E]
        tv = len(V) - alpha(len(V), Es)
        ms = 3 * len(V) + sum(WT[len(e)] for e in Es) - 9 * tv
        st[('blocks' if s == 0 else 'slack-1 atoms', n, 'MIX-slack of M/v', ms, 'tau rises', tv - tau)] += 1
for k, v in sorted(st.items(), key=str): print("   ", k, v)
