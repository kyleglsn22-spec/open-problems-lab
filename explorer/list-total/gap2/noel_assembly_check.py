"""Selftest: block abstraction + assembly CEGAR must (a) find bad cross lists for Noel's blocks, and
(b) confirm that Noel's own cross lists are bad."""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from blocks import block_states
from assembly import assemble
V = ['a', 'b', 0, 1, 2]; E = [(p, t, 0) for p in 'ab' for t in range(3)]
bs = []
for i in range(1, 5):
    Li = set(range(1, 6)) - {i}
    L = {('v', v): Li for v in V}; L.update({('e', k): Li for k in range(len(E))})
    bs.append(sorted(block_states(V, E, L, [0, 1, 2])))
tid = lambda i, j: sorted(set(range(1, 5)) - {i}).index(j)
cross = [((i-1, tid(i, j)), (j-1, tid(j, i))) for i, j in itertools.combinations(range(1, 5), 2)]
r = assemble(bs, cross, list(range(1, 6)), 4)
print('free cross lists:', r[0], r[1] if r[0] == 'bad' else '')

# independent full-graph check of the found lists
from blocks import colourable
FV, FE, FL = [], [], {}
for i in range(1, 5):
    Li = set(range(1, 6)) - {i}
    vs = {'a': (i, 'a'), 'b': (i, 'b')}
    for j in range(1, 5):
        if j != i: vs[tid(i, j)] = (i, j)
    for v in V: FV.append(vs[v]); FL[('v', vs[v])] = Li
    for (p, t, _) in E:
        FL[('e', len(FE))] = Li; FE.append((vs[p], vs[t], 0))
for e, ((b, ti), (b2, tj)) in enumerate(cross):
    i, j = b + 1, b2 + 1
    FL[('e', len(FE))] = set(r[1][e]); FE.append(((i, j), (j, i), 0))
ok, _ = colourable(FV, FE, FL)
print('full graph colourable from found lists:', ok, '(expect False)')
FL2 = dict(FL)
for e in range(len(FE) - 6, len(FE)): FL2[('e', e)] = set(range(1, 6))
print('with cross lists = all 5 colours (size 5):', colourable(FV, FE, FL2)[0], '(expect True)')
