"""README Lemma 13 check: Q8 has two alternate triples X = {0,1,2}, X' = {3,4,7} (independent triples of its 6-cycle
of non-twin points). For every edge g of Q8, Q8 - g + X contains the F7 configuration. Same for X'.
usage: python3 q8_f7.py (seconds)
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import H, has_f7, has_q8
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
ok = True
h = H(8)
for e in Q8: h.add(e)
print("Q8 detected:", has_q8(h))
for X in [(0, 1, 2), (3, 4, 7)]:
    for g in Q8:
        h = H(8)
        for e in Q8:
            if e != g: h.add(e)
        h.add(X); f = has_f7(h); ok &= f
        print("X", X, "remove", g, "F7:", f)
print("ALL CHECKS OK" if ok else "CHECK FAILED")
