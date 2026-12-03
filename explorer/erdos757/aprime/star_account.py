"""Idea-seat on-call 39: the star account, tested on members of Q with maximum degree <= 3.

For max degree <= 3: s = def + max over star partitions of (3 t3 - t2 - 5 t1), def = 3n - 3m.
Two-stage form: I = strongly independent set of degree-3 points (centres of the 3-stars), R = H minus the edges at
I, G_R = intersection graph of R's edges, nu = maximum matching of G_R, delta = m_R - 2 nu. The value of I is
3|I| - nu - 5 (m_R - 2 nu); the max over all strongly independent I is s - def.
P0 formula check; P1 optimal profiles (is t1 = 0 possible; range of t3); P2 maximal I: is the optimum attained,
worst loss; P3 delta in optimal solutions.
Data: connected Q8-free classes up to 12 points with max degree <= 3 and slack <= 2, the nine blocks, the cached
slack-1 classes at 17/19 points, reader S_0..S_2 and the 21-point slack-1 atom (NEGATIVE.md section 1).
usage: [STAR_ALL=1] python3 star_account.py CLASSES_PKL SLACK1_17_PKL SLACK1_19_PKL
"""
import collections, itertools, os, pickle, sys
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from aprime_core import alpha
from f3_hunt import reader
from blocks import BLOCKS, aps

ATOM21 = [(0, 1, 7), (0, 8, 9), (1, 2, 3), (2, 7, 10), (3, 7, 11), (4, 5, 6), (4, 12, 13), (5, 9, 13), (5, 16, 18),
          (6, 8, 13), (6, 16, 20), (7, 9, 16), (8, 11, 12), (9, 10, 12), (10, 11, 13), (14, 15, 16), (14, 17, 18),
          (15, 18, 19), (17, 19, 20)]


def strongly_independent_sets(n, E, maximal_only):
    deg = collections.Counter(v for e in E for v in e); D3 = [v for v in range(n) if deg[v] == 3]
    conflict = nx.Graph(); conflict.add_nodes_from(D3)
    for e in E:
        for u, v in itertools.combinations([x for x in e if deg[x] == 3], 2): conflict.add_edge(u, v)
    comp = nx.complement(conflict)
    if maximal_only:
        return [frozenset(c) for c in nx.find_cliques(comp)] if D3 else [frozenset()]
    out = []   # all independent sets in the conflict graph (small graphs only)
    def go(i, cur):
        if i == len(D3): out.append(frozenset(cur)); return
        go(i + 1, cur)
        if all(not conflict.has_edge(D3[i], u) for u in cur): go(i + 1, cur + [D3[i]])
    go(0, []); return out


def value(E, I):
    R = [e for e in E if not set(e) & I]
    G = nx.Graph(); G.add_nodes_from(range(len(R)))
    for i, j in itertools.combinations(range(len(R)), 2):
        if set(R[i]) & set(R[j]): G.add_edge(i, j)
    nu = len(nx.max_weight_matching(G, maxcardinality=True)); t1 = len(R) - 2 * nu
    return 3 * len(I) - nu - 5 * t1, (len(I), nu, t1)


def analyse(name, n, E, out):
    E = [tuple(e) for e in E]; m = len(E)
    deg = collections.Counter(v for e in E for v in e)
    if max(deg.values()) > 3: return
    s = 3 * n + m - 9 * (n - alpha(n, E)); df = 3 * n - 3 * m
    allI = strongly_independent_sets(n, E, maximal_only=False) if sum(1 for v in deg if deg[v] == 3) <= 22 else None
    maxI = strongly_independent_sets(n, E, maximal_only=True)
    vals_max = [value(E, I) for I in maxI]
    best_max = max(v for v, _ in vals_max)
    if allI is not None:
        vals_all = [value(E, I) for I in allI]; best_all = max(v for v, _ in vals_all)
        profiles = sorted({p for v, p in vals_all if v == best_all})
    else:
        best_all = None; profiles = sorted({p for v, p in vals_max if v == best_max})
    worst = min(v for v, _ in vals_max)
    out['rows'].append((name, n, m, s, df, best_all, best_max, worst, len(maxI), profiles))


ALL = os.environ.get("STAR_ALL") == "1"   # STAR_ALL=1: every max-degree-3 class up to 12 points, any slack


def main():
    out = {'rows': []}
    for n, E in pickle.load(open(sys.argv[1], 'rb')):
        E = list(E)
        if n >= 6 and (ALL or 3 * n + len(E) - 9 * (n - alpha(n, E)) <= 2): analyse('c12', n, E, out)
    for name, A in BLOCKS.items():
        idx = {a: i for i, a in enumerate(sorted(A))}; analyse('block ' + name, 14, [tuple(idx[x] for x in e) for e in aps(A)], out)
    for f, tag in ((sys.argv[2], 's1-17'), (sys.argv[3], 's1-19')):
        for n, E in pickle.load(open(f, 'rb')): analyse(tag, n, list(E), out)
    for K in range(3): analyse('S_%d' % K, *reader(K), out)
    analyse('atom21', 21, ATOM21, out)
    rows = out['rows']
    bad0 = [r for r in rows if r[5] is not None and r[3] != r[4] + r[5]]
    print('classes with max degree <= 3 analysed:', len(rows))
    print('P0 formula s = def + max: checked on', sum(1 for r in rows if r[5] is not None), 'classes, failures', len(bad0))
    t1zero = sum(1 for r in rows if any(p[2] == 0 for p in r[9]))
    print('P1 optimum with t1 = 0 exists in', t1zero, 'of', len(rows), '(profiles are listed as (|I| = t3, nu = t2, t1))')
    att = sum(1 for r in rows if r[5] is None or r[6] == r[5])
    print('P2a some maximal I attains the optimum in', att, 'of', len(rows))
    print('P2a failures (n, m, s, best over all I, best over maximal I):',
          sorted((r[1], r[2], r[3], r[5], r[6]) for r in rows if r[5] is not None and r[6] != r[5]))
    loss = collections.defaultdict(int)
    for r in rows: loss[r[1]] = max(loss[r[1]], (r[5] if r[5] is not None else r[6]) - r[7])
    print('P2b worst loss over maximal I, by n:', dict(sorted(loss.items())))
    dpos = collections.Counter((r[1], r[3]) for r in rows if all(p[2] > 0 for p in r[9]))
    print('P3 classes whose every optimum has t1 > 0 (delta > 0), by (n, s):', dict(sorted(dpos.items())))
    print('named rows (name, n, m, s, def, best over all I, best over maximal I, worst maximal, #maximal I, optimal profiles):')
    for r in rows:
        if r[0] != 'c12': print('   ', r)
    t3r = collections.defaultdict(set)
    for r in rows:
        for p in r[9]: t3r[(r[1], r[3])].add(p[0])
    print('P1 range of t3 in optima by (n, s):', {k: (min(v), max(v)) for k, v in sorted(t3r.items())})


if __name__ == '__main__':
    main()
