"""ATOM3.md section 12: data on the section 9(b) residues (EDGE3 star, s(H) = 0, hub degree 0).
There M = B - y has slack 2 and three points x1, x2, x3 that are pairwise in no common minimum transversal, each lie in
one, and do not form an edge. This lists every such triple in the slack-2 cells of the near-tight catalogue
(Q8-free connected classes, realisable or not, since Q needs no realisability; duplicates across runs removed), with e2 and the degrees.
usage: python3 atom3_res9.py NEAR_TIGHT_LOG.gz   (e.g. ../tight/results/near_tight_classes.log.gz; a few minutes)"""
import gzip, itertools, collections, sys
if len(sys.argv) < 2: sys.exit(__doc__)
seen = set(); stat = collections.Counter(); ex = []
for l in gzip.open(sys.argv[1], 'rt'):
    if not l.startswith('CLASS'): continue
    a = l.replace('(', '').replace(')', '').replace(',', '').split()
    n, m, t = map(int, a[1:4])
    if 3 * n + m - 9 * t != 2 or a[6] != '-': continue
    E = tuple(sorted(tuple(map(int, x.split('.'))) for x in a if x.count('.') == 2))
    if E in seen: continue
    seen.add(E)
    masks = [sum(1 << u for u in e) for e in E]
    T = [b for c in itertools.combinations(range(n), t) for b in [sum(1 << u for u in c)] if all(b & mm for mm in masks)]
    inT = [any(S >> v & 1 for S in T) for v in range(n)]
    co = [[any(S >> u & 1 and S >> v & 1 for S in T) for v in range(n)] for u in range(n)]
    Es = [set(e) for e in E]
    deg = [sum(v in e for e in Es) for v in range(n)]
    found = 0
    for xs in itertools.combinations([v for v in range(n) if inT[v]], 3):
        if any(co[u][v] for u, v in itertools.combinations(xs, 2)) or set(xs) in Es: continue
        e2 = sum(1 for u, v in itertools.combinations(xs, 2) if any(u in e and v in e for e in Es))
        stat[(n, 'triples with e2', e2, 'degrees', tuple(sorted(deg[v] for v in xs)))] += 1; found += 1
        ex.append((n, E, xs))
    stat[(n, 'distinct classes', 'with a triple' if found else 'without')] += 1
for k in sorted(stat, key=str): print(k, stat[k])
print('triples:', ex if ex else 'none')
