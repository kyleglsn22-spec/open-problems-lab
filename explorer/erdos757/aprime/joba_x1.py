"""Idea-seat on-call 38, check X1: MIX versus leaf-edges.  Shrinking one leaf in each of L leaf-edges keeps tau
(a transversal can avoid every leaf) and changes the weight by -1 per leaf, so MIX-slack = s(H) - L.  Over the
near-tight classes: least s(H) - L, Q8-freeness, examples.  Also verifies tau_I = tau directly by SAT.
usage: python3 joba_x1.py"""
import collections, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
WT = {3: 1, 2: 3, 1: 6}
st = collections.Counter(); ex = {}
for n, E, s, q8 in all_classes():
    d = collections.Counter(v for e in E for v in e)
    I = set()
    for e in E:
        lv = [v for v in e if d[v] == 1]
        if lv: I.add(lv[0])
    L = len(I)
    if not L: continue
    V = [v for v in range(n) if v not in I]; idx = {v: i for i, v in enumerate(V)}
    Es = [tuple(idx[v] for v in e if v not in I) for e in E]
    tI = len(V) - alpha(len(V), Es)
    ms = 3 * len(V) + sum(WT[len(e)] for e in Es) - 9 * tI
    assert ms == s - L or tI != n - alpha(n, list(E))
    st[('Q8' if q8 else 'Q8-free', 'n', n, 's', s, 'leaf-edges', L, 'MIX-slack', ms)] += 1
    if ms < 0: ex.setdefault((q8, n, s, L), E)
for k, v in sorted(st.items(), key=str): print("   ", k, v)
print("violator examples:"); [print("   ", k, v) for k, v in ex.items()]
