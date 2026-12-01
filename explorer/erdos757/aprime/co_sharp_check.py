"""Check of Lemma CO-SHARP (STARS.md section 6) on data: for every connected Q8-free class up to 12 points and every
set I of 2 or 3 pairwise non-adjacent points (any degrees >= 1) lying in no minimum transversal, the degree sum is at
most 6|I| + s - 10 (J-count alone gives 6|I| + s - 9). Reports violations and how often the bound is attained.
usage: python3 co_sharp_check.py CLASSES_PKL
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
pkl = sys.argv[1]; sys.argv = [sys.argv[0], "0"]
from aprime_core import alpha
from pendant_leafpair import avoid_ok


def main():
    viol = []; att = collections.Counter(); fails = collections.Counter()
    for n, E in pickle.load(open(pkl, 'rb')):
        E = list(E); a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a)
        deg = collections.Counter(v for e in E for v in e)
        adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
        pts = [v for v in range(n) if deg[v] >= 1]
        for k in (2, 3):
            for I in itertools.combinations(pts, k):
                if any(frozenset(p) in adj for p in itertools.combinations(I, 2)): continue
                D = sum(deg[v] for v in I)
                if D <= 6 * k + s - 11: continue          # cannot reach the bound, skip the expensive test
                if avoid_ok(n, E, a, set(I)): continue
                fails[k] += 1
                if D > 6 * k + s - 10: viol.append((n, s, I, [deg[v] for v in I], E))
                else: att[(k, s)] += 1
    print('non-co-optimal sets with degree sum >= 6|I| + s - 10, by |I|:', dict(fails))
    print('violations of the sharpened bound:', len(viol))
    for v in viol[:10]: print('   ', v)
    print('sets attaining 6|I| + s - 10, by (|I|, s):', dict(sorted(att.items())))


if __name__ == '__main__':
    main()
