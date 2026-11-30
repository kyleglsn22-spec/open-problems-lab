"""Per-class E2 count: for each slack-2 atom with least cut 3, does some 3-cut have a side that is a
slack <= 1 member (on the induced edges) with 10 or 12 points?  Also the induced-subset version: does the atom
contain ANY induced slack <= 1 subset on 10/12 points (not necessarily a cut side)?
usage: python3 joba_cuts3b.py"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_cuts2 import bipartitions, slack
st = collections.Counter()
for n, E, s, q8 in all_classes():
    if s != 2 or q8: continue
    if any(True for k in (1, 2) for F in itertools.combinations(E, k) for _ in bipartitions(n, E, F, k)): continue
    cut3 = False; side = False; best = None
    for F in itertools.combinations(E, 3):
        for A, B, cross in bipartitions(n, E, F, 3):
            cut3 = True
            for S in (A, B):
                sS = slack(sorted(S), E)
                if len(S) in (10, 12) and sS <= 1: side = True
                if best is None or (sS, len(S)) < best: best = (sS, len(S))
    st[(n, 'cut3' if cut3 else 'least cut > 3', 'has 10/12-pt slack<=1 side' if side else 'no such side', 'min (slack,size) of a side', best)] += 1
for k, v in sorted(st.items(), key=str): print("   ", k, v)
