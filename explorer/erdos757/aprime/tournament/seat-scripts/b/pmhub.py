"""PM-hub test: does every circuit have an independent set I of exactly k+1 degree-3 points with delta(I)=0
(remaining edges perfectly pairable)?  Also: smallest |I| attaining val >= k+1, and frequency among all (k+1)-sets."""
import sys, ast, itertools, collections, random
sys.path.insert(0, '.')
from lib import *
fn, n = sys.argv[1], int(sys.argv[2]); mode = sys.argv[3] if len(sys.argv) > 3 else 'exh'
k = (n-2)//9; hist = collections.Counter(); fr = []
for line in open(fn):
    if not line.startswith('(('): continue
    E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E)
    good = tot = 0
    if mode == 'exh':
        it = itertools.combinations(D3, k+1)
    else:
        rng = random.Random(1)
        def gen():
            for _ in range(int(mode)):
                I = []; order = D3[:]; rng.shuffle(order)
                for v in order:
                    if len(I) == k+1: break
                    if not (adj[v] & set(I)): I.append(v)
                if len(I) == k+1: yield tuple(I)
        it = gen()
    for I in it:
        if any(q in adj[p] for p, q in itertools.combinations(I, 2)): continue
        tot += 1
        if val(E, I) == k+1: good += 1
    hist[good > 0] += 1; fr.append(good/max(tot, 1))
print(fn.split('/')[-1], 'n', n, 'circuits with a (k+1)-set, delta=0:', dict(hist), 'fraction of independent (k+1)-sets that are perfect: min %.3f mean %.3f max %.3f' % (min(fr), sum(fr)/len(fr), max(fr)))
