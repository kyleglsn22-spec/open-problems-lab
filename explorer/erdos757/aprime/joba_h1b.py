"""H1 detail: in the blocks, why N = H - {x,y,z,y0} (star edge xyz with centre y0) is or is not an atom.
usage: python3 joba_h1b.py"""
import collections, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_g1 import cuts
from joba_h123 import relabel
c = collections.Counter()
for n, E, s, q8 in all_classes():
    if s != 0 or q8 or n != 14: continue
    d = collections.Counter(v for e in E for v in e)
    for e in E:
        if any(d[v] != 2 for v in e): continue
        pairs = [set([f for f in E if v in f and f != e][0]) - {v} for v in e]
        y0 = (pairs[0] & pairs[1] & pairs[2]).pop()
        nN, EN = relabel([v for v in range(n) if v not in set(e) | {y0}], E)
        dN = collections.Counter(v for f in EN for v in f)
        c[('j', d[y0] - 3, 'N degree-1 points', sum(1 for v in range(nN) if dN[v] == 1),
           'least cut', min([k for k, _, _ in cuts(nN, EN)], default=None))] += 1
for k, v in sorted(c.items(), key=str): print("   ", k, v)
