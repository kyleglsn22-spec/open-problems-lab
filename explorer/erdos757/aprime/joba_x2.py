"""Idea-seat on-call 38, check X2: rows (A, m2, m1) with A = 3(n-|I|) + m3 - 9 tau_I over all independent I, for
(a) all connected Q8-free classes up to NMAX points and (b) the 30 Q8-free 17-point MIX violators (leafy slack-2
classes with 3 leaf-edges).  MIX(w2, w1) holds iff A + w2 m2 + w1 m1 >= 0 on every row.
Reports: least MIX-slack on (b) over I with at most j leaves (j = 0..3) at (3, 6); feasible (w2, w1) region on a grid.
usage: python3 joba_x2.py CLASSES_PKL NMAX
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used NMAX = 11."""
import collections, pickle, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from joba_cuts import all_classes
from joba_mix import mix_all
rows = set(); viol = []
for n, E in pickle.load(open(sys.argv[1], 'rb')):
    if n > int(sys.argv[2]): continue
    I, pI, m, tauI, ms = mix_all(n, list(E))
    A = 3 * (n - pI) + m[0] - 9 * tauI
    rows |= set(zip(A.tolist(), m[1].tolist(), m[2].tolist()))
for n, E, s, q8 in all_classes():
    if q8 or n != 17 or s != 2: continue
    d = collections.Counter(v for e in E for v in e)
    if sum(1 for e in E if any(d[v] == 1 for v in e)) == 3: viol.append((n, list(E), d))
st = collections.Counter(); vrows = set()
for n, E, d in viol:
    I, pI, m, tauI, ms = mix_all(n, E)
    leaves = sum(1 << v for v in range(n) if d[v] == 1)
    nl = np.zeros(len(I), dtype=np.int64)
    for v in range(n):
        if d[v] == 1: nl += (I >> v) & 1
    for j in range(4):
        sel = nl <= j
        st[('violator class', 'I with <= %d leaves' % j, 'least MIX-slack (3,6)', int(ms[sel].min()))] += 1
    A = 3 * (n - pI) + m[0] - 9 * tauI
    vrows |= set(zip(A.tolist(), m[1].tolist(), m[2].tolist()))
print(f"{len(viol)} violator classes"); [print("   ", k, v) for k, v in sorted(st.items(), key=str)]
def ok(R, w2, w1): return all(a + w2 * b + w1 * c >= 0 for a, b, c in R)
print("grid of (w2, w1) where MIX holds: small classes only / small + violators")
for w2 in (3, 3.5, 4, 4.5, 5, 6):
    line = []
    for w1 in (6, 7, 8, 9, 10, 12):
        line.append(f"{w1}:{'Y' if ok(rows, w2, w1) else 'n'}/{'Y' if ok(rows | vrows, w2, w1) else 'n'}")
    print("    w2 =", w2, " ".join(line))
