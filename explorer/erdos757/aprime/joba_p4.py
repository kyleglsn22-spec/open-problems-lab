"""Case P4 census (idea-seat on-call 32/33): over all 118,969 connected Q8-free members of C up to 12 points
(cached class list, as in edge_drop.py), the leafless ones in which no edge holds two degree-2 points.
Slack distribution by n, compared with all leafless classes; least-slack examples.
usage: python3 joba_p4.py CLASSES_PKL
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used the full 12-point list."""
import collections, pickle, sys, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
P4 = collections.Counter(); ALL = collections.Counter(); ex = {}
for n, E in pickle.load(open(sys.argv[1], 'rb')):
    d = collections.Counter(v for e in E for v in e)
    if min(d[v] for v in range(n)) < 2: continue
    s = 3 * n + len(E) - 9 * (n - alpha(n, list(E)))
    ALL[(n, s)] += 1
    if all(sum(1 for v in e if d[v] == 2) <= 1 for e in E):
        n2 = sum(1 for v in range(n) if d[v] == 2)
        P4[(n, s)] += 1
        if s <= min([k[1] for k in ex if k[0] == n] + [99]): ex[(n, s)] = (n2, E)
print("leafless classes (n, slack) -> count, all / P4:")
for k in sorted(ALL): print("   ", k, ALL[k], P4.get(k, 0))
print("least-slack P4 examples (n, s) -> (#deg-2 points, edges):")
for k in sorted(ex): print("   ", k, ex[k])
