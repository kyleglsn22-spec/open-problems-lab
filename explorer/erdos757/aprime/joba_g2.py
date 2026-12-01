"""Idea-seat on-call 32, check G2 (pullback rehearsal one level up) and the G3 leaf detail.
G2: every slack-1 class M at 19 points in the cached sample (every 30th class) and at 17 points; all its 2-edge cuts
K|R (R = the side of larger slack); every D2 move with M' in Q.  In M' (n - 2 points): is there still a <= 2-edge
cut, and is one side exactly the image of R?  Buckets: R touched (v or a in R) / R intact and still a cut side /
R intact but cut changed / no cut left.
G3 leaf detail: in blocks, for the D2 moves whose 12-point parent has a leaf, is the leaf b?
usage: python3 joba_g2.py"""
import collections, pickle, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_cuts2 import slack
from joba_g1 import cuts, d2_moves, leafless
G2 = collections.Counter(); G3 = collections.Counter()
for path in ('/home/user/work/slack1_17.pkl', '/home/user/work/slack1_19s.pkl'):
    for n, E in pickle.load(open(path, 'rb')):
        E = [tuple(e) for e in E]
        cs = [(k, A, B) for k, A, B in cuts(n, E) if k <= 2]
        Rs = []
        for k, A, B in cs:
            R = A if slack(sorted(A), E) >= slack(sorted(B), E) else B
            Rs.append(frozenset(R))
        G2[(n, 'classes')] += 1; G2[(n, 'cut sides R (s(R))', tuple(sorted(slack(sorted(R), E) for R in Rs)))] += 1
        for v, a, b, g, fourth, st, n2, E2, idx in d2_moves(n, E):
            if st != 'in Q': continue
            c2 = cuts(n2, E2)
            sides = {frozenset(S) for _, A, B in c2 for S in (A, B)}
            for R in Rs:
                if v in R or a in R: key = 'R touched'
                elif not c2: key = 'R intact, no cut left'
                elif frozenset(idx[x] for x in R) in sides: key = 'R intact and still a cut side'
                else: key = 'R intact, cut changed'
                G2[(n, key, 'leafless M\'' if leafless(n2, E2) else 'M\' has a leaf')] += 1
for n, E, s, q8 in all_classes():
    if s != 0 or q8 or n != 14: continue
    for v, a, b, g, fourth, st, n2, E2, idx in d2_moves(n, E):
        if st != 'in Q' or leafless(n2, E2): continue
        d = collections.Counter(x for e in E2 for x in e)
        leaves = [x for x in range(n2) if d[x] < 2]
        G3[('leaf is b' if leaves == [idx[b]] else 'leaves', tuple(d[x] for x in leaves), 'd_H(b)', sum(1 for e in E if b in e))] += 1
print("G2:"); [print("   ", k, v) for k, v in sorted(G2.items(), key=str)]
print("G3 leaf detail:"); [print("   ", k, v) for k, v in sorted(G3.items(), key=str)]
