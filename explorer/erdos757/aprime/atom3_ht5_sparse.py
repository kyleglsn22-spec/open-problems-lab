"""ATOM3.md section 11: HT5 webs among the slack-1 classes of the near-tight catalogue, and whether the EDGE3 gadget
(hub y on edge ypq, pencil {k_i, y, x_i}, edge k1k2k3) can be added without breaking sparsity e(S) <= |S| - 2.
Adding the gadget to S + {y, k1, k2, k3} adds 4 points and 5 edges, so H stays sparse iff no S containing
x1, x2, x3, p, q has e_M(S) >= |S| - 2 (a tight set of M).
usage: python3 atom3_ht5_sparse.py NEAR_TIGHT_LOG.gz   (e.g. ../tight/results/near_tight_classes.log.gz; about 4 min)"""
import gzip, itertools, collections, sys
if len(sys.argv) < 2: sys.exit(__doc__)
def load(path):
    for l in gzip.open(path, 'rt'):
        if not l.startswith('CLASS'): continue
        a = l.replace('(', '').replace(')', '').replace(',', '').split()
        n, m, t = map(int, a[1:4])
        yield n, m, t, a[5], a[6], [tuple(map(int, x.split('.'))) for x in a if x.count('.') == 2]
stat = collections.Counter(); ex = []
for n, m, t, verdict, q8, E in load(sys.argv[1]):
    if 3 * n + m - 9 * t != 1: continue
    if q8 != '-': stat[(n, 'skipped (contains Q8)')] += 1; continue   # Q needs no realisability, so MONO-BAD classes stay
    masks = [sum(1 << u for u in e) for e in E]
    T = [b for c in itertools.combinations(range(n), t) for b in [sum(1 << u for u in c)] if all(b & mm for mm in masks)]
    Es = [set(e) for e in E]
    coed = lambda a, b: any(a in e and b in e for e in Es)
    def min_tight(five):
        f = sum(1 << u for u in five); rest = [u for u in range(n) if not f >> u & 1]
        for r in range(len(rest) + 1):
            for c in itertools.combinations(rest, r):
                S = f | sum(1 << u for u in c)
                if sum(1 for mm in masks if mm & S == mm) >= bin(S).count('1') - 2: return bin(S).count('1')
        return 0
    webs = 0
    for p, q in itertools.combinations(range(n), 2):
        if coed(p, q): continue
        good = [S for S in T if S >> p & 1 or S >> q & 1]
        cand = [u for u in range(n) if u not in (p, q) and any(S >> u & 1 for S in good)]
        for xs in itertools.combinations(cand, 3):
            if set(xs) in Es: continue
            xm = sum(1 << u for u in xs)
            if any(bin(S & xm).count('1') >= 2 for S in good): continue
            webs += 1; sz = min_tight(xs + (p, q))
            stat[(n, 'HT5 configurations, smallest tight set containing all five', sz)] += 1
            if sz == 0 and len(ex) < 5: ex.append((n, E, xs, (p, q)))
    stat[(n, 'Q8-free classes', 'with HT5' if webs else 'without')] += 1
for k in sorted(stat, key=str): print(k, stat[k])
print('gadget-sparse examples (size 0 above):', ex if ex else 'none')
