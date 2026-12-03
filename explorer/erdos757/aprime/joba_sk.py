"""Idea-seat on-call 37 (skeleton lens), checks S1-S2.
An edge g of M is critical if tau(M - g) = tau(M) - 1.
S1: is every Q8-free slack-1 class on disk edge-critical (near-tight log; cached 17/19-point lists; the 21-point
    atom of NEGATIVE.md)?
S2: for the reader's 5/9 family S_0, S_1, S_2 (11, 20, 29 points) and every connected slack-6 class up to 12 points
    with exactly two forced points: number of critical edges, and skeletons M0 (delete non-critical edges one at a
    time until all remaining edges are critical) over several random orders; the components of M0 (block / isolated
    point / edge-critical non-block with (size, slack)) and r = edges removed; is the skeleton type unique?
usage: python3 joba_sk.py CLASSES_PKL"""
import collections, itertools, pickle, random, os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes, edge_components
random.seed(1)


def tau(n, E): return n - alpha(n, list(E))


def critical(n, E):
    t = tau(n, E); return [g for g in E if tau(n, [e for e in E if e != g]) == t - 1]


def comps_full(n, E):
    cs = edge_components(n, E); cov = set().union(*cs) if cs else set()
    return cs + [{v} for v in range(n) if v not in cov]


def skeleton(n, E, order):
    E = list(E); t = tau(n, E)
    changed = True
    while changed:
        changed = False
        for g in order:
            if g in E and tau(n, [e for e in E if e != g]) == t:
                E.remove(g); changed = True
    out = []
    for C in comps_full(n, E):
        C = sorted(C); idx = {v: i for i, v in enumerate(C)}
        EC = [tuple(idx[v] for v in e) for e in E if set(e) <= set(C)]
        k = len(C); s = 3 * k + len(EC) - 9 * tau(k, EC)
        out.append('point' if k == 1 else 'block' if (k, len(EC), s) == (14, 12, 0) else f'crit({k},{s})')
    return tuple(sorted(collections.Counter(out).items())), len(E)


def reader(K):
    O = [0, 49, 75, 83, 98, 101, 117, 119, 121, 159, 269]
    pts = set(Fr(x) for x in O); cur = [Fr(x) for x in O]
    for _ in range(K):
        cur = [101 + Fr(18, 269) * x for x in cur]; pts |= set(cur)
    A = sorted(pts); idx = {a: i for i, a in enumerate(A)}
    E = [tuple(sorted((i, idx[(A[i] + A[k]) / 2], k))) for i, k in itertools.combinations(range(len(A)), 2) if (A[i] + A[k]) / 2 in idx]
    return len(A), E


def main():
    S1 = collections.Counter(); bad = []
    src = [(n, list(E)) for n, E, s, q8 in all_classes() if s == 1 and not q8]
    for p in ('/home/user/work/slack1_17.pkl', '/home/user/work/slack1_19s.pkl'):
        src += [(n, [tuple(e) for e in E]) for n, E in pickle.load(open(p, 'rb'))]
    src.append((21, [(0,1,7),(0,8,9),(1,2,3),(2,7,10),(3,7,11),(4,5,6),(4,12,13),(5,9,13),(5,16,18),(6,8,13),(6,16,20),(7,9,16),(8,11,12),(9,10,12),(10,11,13),(14,15,16),(14,17,18),(15,18,19),(17,19,20)]))
    seen = set()
    for n, E in src:
        key = (n, tuple(sorted(E)))
        if key in seen: continue
        seen.add(key)
        c = critical(n, E); ok = len(c) == len(E)
        S1[(n, 'edge-critical' if ok else 'NOT edge-critical')] += 1
        if not ok and len(bad) < 5: bad.append((n, E))
    print("S1 (slack-1 classes):"); [print("   ", k, v) for k, v in sorted(S1.items())]
    print("   failures:", bad)
    print("S2:")
    cases = [('reader S_%d' % K,) + reader(K) for K in range(3)]
    for n, E in pickle.load(open(sys.argv[1], 'rb')):
        E = list(E); t = tau(n, E)
        if 3 * n + len(E) - 9 * t != 6: continue
        forced = [v for v in range(n) if tau(n, E + [(v,)]) > t]
        if len(forced) == 2: cases.append(('slack-6 two-forced', n, E))
    agg = collections.Counter()
    for lab, n, E in cases:
        t = tau(n, E); s = 3 * n + len(E) - 9 * t
        nc = len(critical(n, E))
        sk = set()
        for _ in range(6):
            order = list(E); random.shuffle(order); sk.add(skeleton(n, E, order))
        types = tuple(sorted((ty, len(E) - m) for ty, m in sk))
        if lab.startswith('reader'):
            print("   ", lab, 'n', n, 'm', len(E), 'tau', t, 's', s, 'critical', nc, 'skeletons (type, r):', types)
        else:
            agg[(n, 'critical/m', f'{nc}/{len(E)}', 'skeleton types', types)] += 1
    print("   slack-6 classes up to 12 points with exactly two forced points, by skeleton:")
    for k, v in sorted(agg.items(), key=str): print("       ", k, v)


if __name__ == '__main__':
    main()
