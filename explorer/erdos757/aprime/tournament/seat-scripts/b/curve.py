"""Mean val(I) and P(val >= k+1) for uniform-ish random independent sets of each size h (random order, first h compatible)."""
import sys, ast, collections, random
sys.path.insert(0, '.')
from lib import *
fn, n, N, lim = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); k = (n-2)//9; rng = random.Random(3)
acc = collections.defaultdict(list); nc = 0; worst = collections.defaultdict(lambda: 1.0)
for line in open(fn):
    if not line.startswith('(('): continue
    nc += 1
    if nc > lim: break
    E = ast.literal_eval(line.strip()); deg, adj, D3 = setup(n, E); per = collections.defaultdict(list)
    for _ in range(N):
        order = D3[:]; rng.shuffle(order); I = []
        for v in order:
            if not (adj[v] & set(I)):
                I.append(v)
                if (len(I) - k - 1) % 2 == 0 and len(I) >= k+1: per[len(I)].append(val(E, I))
    for h, l in per.items():
        acc[h] += l
        if len(l) >= N//2: worst[h] = min(worst[h], sum(v >= k+1 for v in l)/len(l))
print(fn.split('/')[-1], 'n', n, 'k+1 =', k+1, 'threshold for first moment: mean > k-1 =', k-1)
for h in sorted(acc):
    l = acc[h]
    if len(l) < 50: continue
    print('  h=%d (h/n %.3f): samples %d  mean val %.2f  P(val>=k+1) %.3f  worst circuit P %.3f' % (h, h/n, len(l), sum(l)/len(l), sum(v >= k+1 for v in l)/len(l), worst[h]))
