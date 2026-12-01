"""CO-OPT threshold: over all connected Q8-free classes up to 12 points (any slack), the least slack at which some
set I of pairwise non-adjacent points of degree >= 3 with |I| = k (k = 1..4) lies in no minimum transversal.
Classes are scanned in order of slack, so the first failure for each k gives the threshold.
usage: python3 co_opt_threshold.py CLASSES_PKL
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
pkl = sys.argv[1]; sys.argv = [sys.argv[0], "0"]
from aprime_core import alpha
from pendant_leafpair import avoid_ok


def main():
    rows = []
    for n, E in pickle.load(open(pkl, 'rb')):
        E = list(E); a = alpha(n, E); rows.append((3 * n + len(E) - 9 * (n - a), n, E, a))
    rows.sort(key=lambda r: (r[0], r[1]))
    first = {}; tested = collections.Counter(); ex = {}
    for s, n, E, a in rows:
        if len(first) == 4: break
        deg = collections.Counter(v for e in E for v in e); big = [v for v in range(n) if deg[v] >= 3]
        adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
        for k in range(1, 5):
            if k in first: continue
            for I in itertools.combinations(big, k):
                if any(frozenset(p) in adj for p in itertools.combinations(I, 2)): continue
                tested[(k, s)] += 1
                if not avoid_ok(n, E, a, set(I)):
                    first[k] = s; ex[k] = (n, s, I, [deg[v] for v in I], E); break
    print('least slack at which CO-OPT fails, by |I|:', dict(sorted(first.items())))
    for k in sorted(ex): print('   witness |I| =', k, ex[k])
    print('sets tested by (|I|, slack) up to the thresholds:', dict(sorted(tested.items())))


if __name__ == '__main__':
    main()
