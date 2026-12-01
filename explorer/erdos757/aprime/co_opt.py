"""Idea-seat on-call 39 follow-up, conjecture CO-OPT: in a connected member of Q with slack <= 2, every set I of
pairwise non-adjacent points of degree >= 3 lies in a minimum transversal (tau(M - I) = tau(M) - |I|).
T1: near-tight log (Q8-free, connected, slack 0/1/2, up to 28 points) plus the nine blocks: every such I with
|I| = 3 and every maximal such I. "Non-trivial" = |I| >= 3 and degree sum <= 6|I| + s - 9 (J-type counting does not
force it). T2: reader S_0..S_2 (slack 6), for information. T4: the max-degree-3 classes (10,1) and (17,1) where every
optimal star partition has a lone edge.
usage: python3 co_opt.py
"""
import collections, gzip, itertools, os, sys
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from aprime_core import alpha, H, has_q8
sys.argv = [sys.argv[0], "0"]
from pendant_leafpair import avoid_ok
from f3_hunt import reader, connected
from blocks import BLOCKS, aps


def near_tight():
    seen = set(); path = os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')
    for line in gzip.open(path, 'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
        E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
        if (n, E) in seen: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        if not has_q8(h) and connected(n, list(E)): yield n, list(E)


def candidates(n, E):
    deg = collections.Counter(v for e in E for v in e); big = [v for v in range(n) if deg[v] >= 3]
    G = nx.Graph(); G.add_nodes_from(big)
    for e in E:
        for u, v in itertools.combinations([x for x in e if deg[x] >= 3], 2): G.add_edge(u, v)
    comp = nx.complement(G)
    maximal = {frozenset(c) for c in nx.find_cliques(comp)} if big else set()
    triples = {frozenset(c) for c in itertools.combinations(big, 3) if not any(G.has_edge(a, b) for a, b in itertools.combinations(c, 2))}
    return deg, maximal | triples, maximal


def test(name, n, E, st, fails, verbose=False):
    a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a)
    deg, cands, maximal = candidates(n, E)
    for I in cands:
        if len(I) < 3 and I not in maximal: continue
        nontriv = len(I) >= 3 and sum(deg[v] for v in I) <= 6 * len(I) + s - 9
        ok = avoid_ok(n, E, a, set(I))
        st[(name, s, 'nontrivial' if nontriv else 'trivial', ok)] += 1
        if nontriv: SIZES[(name.split()[0], len(I))] += 1
        if not ok and (len(fails) < 60 or verbose):
            fails.append((name, n, s, len(I), sorted(deg[v] for v in I), 'nontrivial' if nontriv else 'trivial', sorted(I), E if verbose else ''))
    return s


SIZES = collections.Counter()


def t4():
    import star_account as SA
    print('T4: max-degree-3 classes at (10,1) and (17,1) where every optimal star partition has a lone edge')
    for n, E in near_tight():
        deg = collections.Counter(v for e in E for v in e)
        if max(deg.values()) > 3: continue
        a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a)
        if (n, s) not in ((10, 1), (17, 1)): continue
        best = None
        for I in SA.strongly_independent_sets(n, E, maximal_only=False):
            v, p = SA.value(E, I)
            if best is None or v > best[0]: best = (v, [(I, p)])
            elif v == best[0]: best[1].append((I, p))
        if all(p[2] > 0 for I, p in best[1]):
            I, p = best[1][0]
            R = [e for e in E if not set(e) & I]
            G = nx.Graph(); G.add_nodes_from(range(len(R)))
            for i, j in itertools.combinations(range(len(R)), 2):
                if set(R[i]) & set(R[j]): G.add_edge(i, j)
            M = nx.max_weight_matching(G, maxcardinality=True); used = {x for e in M for x in e}
            lone = [R[i] for i in range(len(R)) if i not in used]
            print('   ', (n, s), 'edges', E)
            print('        optimal: 3-star centres', sorted(I), 'pairs', sorted(tuple(sorted((R[i], R[j]))) for i, j in M),
                  'lone edges', lone, 'their degrees', [[deg[x] for x in e] for e in lone])


def main():
    st = collections.Counter(); fails = []; sizes = collections.Counter()
    for n, E in near_tight():
        s = test('near-tight', n, E, st, fails); sizes[(n, s)] += 1
    for nm, A in BLOCKS.items():
        idx = {x: i for i, x in enumerate(sorted(A))}; test('block', 14, [tuple(idx[x] for x in e) for e in aps(A)], st, fails)
    print('T1 classes by (n, s):', dict(sorted(sizes.items())))
    print('T1 counts (source, slack, kind, holds): number of sets I')
    for k in sorted(st): print('   ', k, st[k])
    print('T1 failures (first 60):')
    for f in fails: print('   ', f)
    st2 = collections.Counter(); f2 = []
    for K in range(3):
        n, E = reader(K); test('S_%d' % K, n, E, st2, f2)
    print('T2 reader members: counts', dict(st2))
    for f in f2: print('   ', f)
    print('non-trivial sets by (source, |I|):', dict(sorted(SIZES.items())))
    t4()


if __name__ == '__main__':
    main()
