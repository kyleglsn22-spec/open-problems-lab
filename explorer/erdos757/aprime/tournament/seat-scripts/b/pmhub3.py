"""Sampled (k+1)-slice test at larger n: bad sets (delta>0), their delta, and one-swap repair (to delta-2 or better)."""
import sys, ast, itertools, collections, random
sys.path.insert(0, '.')
from lib import *
fn, n, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); k = (n-2)//9; rng = random.Random(7)
nb = tot = stuck = 0; dv = collections.Counter(); nc = 0
for line in open(fn):
    if not line.startswith('(('): continue
    nc += 1
    E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E); seen = set()
    for _ in range(N):
        I = []; order = D3[:]; rng.shuffle(order)
        for v in order:
            if len(I) == k+1: break
            if not (adj[v] & set(I)): I.append(v)
        I = frozenset(I)
        if len(I) < k+1 or I in seen: continue
        seen.add(I); tot += 1; v0 = val(E, I)
        if v0 == k+1: continue
        nb += 1; dv[k+1-v0] += 1; ok = False
        for x in I:
            J = I - {x}
            for y in D3:
                if y in I or (adj[y] & J): continue
                if val(E, J | {y}) > v0: ok = True; break
            if ok: break
        if not ok: stuck += 1; print('STUCK', sorted(I), v0, E)
print(fn.split('/')[-1], 'n', n, 'circuits', nc, 'sets', tot, 'bad', nb, 'delta', dict(dv), 'no improving single swap:', stuck)
