"""Pair property of the 14-point record blocks (used in Theorem 6 of README.md): for each of the ten known
14-point sets (nine classes, ../slack/blocks.py), every two of its 14 points lie together in some minimum
transversal (size 6). Also reports triples, which do NOT all lie in one (about 35 bad triples per block).
usage: python3 block_pairs.py
"""
import os, sys
from itertools import combinations
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "slack"))
import blocks

ok = True
for name, A in blocks.BLOCKS.items():
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    E = [tuple(sorted((idx[a], idx[b], idx[c]))) for (a, b, c) in blocks.aps(A)]
    assert len(A) == 14 and len(E) == 12
    assert not any(all(set(S) & set(e) for e in E) for S in combinations(range(14), 5)), "tau < 6"
    MT = [set(S) for S in combinations(range(14), 6) if all(set(S) & set(e) for e in E)]
    badpairs = [p for p in combinations(range(14), 2) if not any(set(p) <= T for T in MT)]
    badtriples = [t for t in combinations(range(14), 3) if not any(set(t) <= T for T in MT)]
    print("%s: %d minimum transversals of size 6; pairs not in one: %d; triples not in one: %d"
          % (name, len(MT), len(badpairs), len(badtriples)))
    ok &= not badpairs
print("PAIR PROPERTY HOLDS" if ok else "PAIR PROPERTY FAILS")
