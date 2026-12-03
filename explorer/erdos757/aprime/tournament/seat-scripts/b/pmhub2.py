"""On the (k+1)-slice: classify bad sets (delta>0) and test single-swap repair (remove one hub, add any free degree-3 point)."""
import sys, ast, itertools, collections
sys.path.insert(0, '.')
from lib import *
fn, n = sys.argv[1], int(sys.argv[2]); k = (n-2)//9; lim = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
shape = collections.Counter(); stuck = 0; nbad = 0; ncirc = 0; dvals = collections.Counter()
for line in open(fn):
    if not line.startswith('(('): continue
    ncirc += 1
    if ncirc > lim: break
    E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E)
    sets = [frozenset(I) for I in itertools.combinations(D3, k+1) if not any(q in adj[p] for p, q in itertools.combinations(I, 2))]
    V = {I: val(E, I) for I in sets}
    for I, v in V.items():
        if v == k+1: continue
        nbad += 1; dvals[k+1-v] += 1
        R = [e for e in E if not (set(e) & I)]
        # components of the intersection graph of R, and isolated R-edges
        par = list(range(len(R)))
        def f(a):
            while par[a] != a: par[a] = par[par[a]]; a = par[a]
            return a
        byp = collections.defaultdict(list)
        for i, e in enumerate(R):
            for p in e: byp[p].append(i)
        for l in byp.values():
            for a in l[1:]: par[f(a)] = f(l[0])
        sizes = sorted(collections.Counter(f(i) for i in range(len(R))).values())
        shape[('comp sizes', tuple(sizes)) if len(sizes) > 1 else ('connected',)] += 1
        ok = False
        for x in I:
            J = I - {x}
            for y in D3:
                if y in I or (adj[y] & J): continue
                if V.get(J | {y}, 0) == k+1: ok = True; break
            if ok: break
        if not ok: stuck += 1
print(fn.split('/')[-1], 'circuits', min(ncirc, lim), 'bad (k+1)-sets', nbad, 'delta values', dict(dvals), 'not repairable by one swap:', stuck)
for s, c in shape.most_common(8): print('   ', c, s)
