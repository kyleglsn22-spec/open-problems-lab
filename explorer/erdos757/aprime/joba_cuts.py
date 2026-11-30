"""Job (a), idea-seat on-call 29, requests C1-C3: small edge cuts in near-tight classes.

A nontrivial edge cut: a set F of edges whose removal leaves at least two components that contain an edge.
C1  least nontrivial cut size (up to 3) for every connected class of the near-tight log with slack <= 1 (Q8-free),
    with side sizes and attachment points per side (for a cut of size 2).
C2  atoms (no nontrivial cut with <= 2 edges) over all near-tight classes, by (n, m, slack, Q8?).
C3  for slack-1 Q8-free classes with a 2-edge cut whose crossing edges each have one point on the big side (core K)
    and two on the small side (remainder R): isomorphism types of (R, P1, P2) and its profile
    (tau(R), +meets P2, +meets P1, +meets both) minus tau(R), and the core profile
    (through p1, through p2, through both) minus tau(K).
usage: python3 joba_cuts.py
"""
import collections, gzip, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import networkx as nx
from networkx.algorithms import isomorphism as iso
from aprime_core import H, has_q8, alpha, indep_at_least
NT = os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')


def all_classes():
    seen = set()
    for line in gzip.open(NT, 'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
        E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
        if (n, E) in seen: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        yield n, E, 3 * n + m - 9 * t, has_q8(h)


def edge_components(n, E):
    par = list(range(n))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for e in E:
        par[f(e[0])] = f(e[1]); par[f(e[1])] = f(e[2])
    comps = collections.defaultdict(set)
    for e in E: comps[f(e[0])] |= set(e)
    return list(comps.values())


def least_cut(n, E, cmax=3):
    for c in range(1, cmax + 1):
        for F in itertools.combinations(E, c):
            rest = [e for e in E if e not in F]
            comps = edge_components(n, rest)
            if len(comps) >= 2: yield c, F, comps
        else:
            continue
    return


def tau_meet(pts, E, req):
    """least transversal of E (on point list pts) meeting every set in req, minus nothing."""
    idx = {v: i for i, v in enumerate(pts)}; k = len(pts)
    edges = [tuple(idx[v] for v in e) for e in E] + [tuple(idx[v] for v in r) for r in req]
    a = k
    while not indep_at_least(k, edges, a): a -= 1
    return k - a


def marked_graph(pts, E, P1, P2):
    G = nx.Graph()
    for v in pts: G.add_node(v, t=('p', (v in P1) + 2 * (v in P2)))
    for i, e in enumerate(E):
        G.add_node(('e', i), t=('e', 0))
        for v in e: G.add_edge(v, ('e', i))
    return G


def main():
    c1 = collections.Counter(); atoms = collections.Counter(); rem_types = []; rem_count = collections.Counter(); core_prof = collections.Counter()
    for n, E, s, q8 in all_classes():
        cuts = list(itertools.islice(least_cut(n, E, 2), 0, None))
        mincut = min((c for c, _, _ in cuts), default=None)
        if mincut is None: atoms[(n, len(E), s, q8)] += 1
        if s <= 1 and not q8:
            if mincut is None:
                # look for 3-cuts only to report the size
                c3 = next((c for c, _, _ in least_cut(n, E, 3) if c == 3), None)
                c1[(s, n, 'least cut', c3 if c3 else '>3')] += 1
                continue
            best = [x for x in cuts if x[0] == mincut]
            sizes = set()
            for c, F, comps in best:
                # merge to two sides: smallest component vs the rest
                comps = sorted(comps, key=len); A = comps[0]; B = set().union(*comps[1:])
                attA = {v for e in F for v in e if v in A}; attB = {v for e in F for v in e if v in B}
                sizes.add((len(A), n - len(A), len(attA), len(attB)))
                if s == 1 and c == 2 and all(len(set(e) & B) == 1 and len(set(e) & A) == 2 for e in F):
                    R = sorted(A); K = sorted(v for v in range(n) if v not in A)
                    ER = [e for e in E if set(e) <= A]; EK = [e for e in E if set(e) <= set(K)]
                    P = [tuple(sorted(set(e) & A)) for e in F]; p = [list(set(e) & set(K))[0] for e in F]
                    tR = tau_meet(R, ER, [])
                    prof = (tau_meet(R, ER, [P[1]]) - tR, tau_meet(R, ER, [P[0]]) - tR, tau_meet(R, ER, P) - tR)
                    tK = tau_meet(K, EK, [])
                    kp = (tau_meet(K, EK, [(p[0],)]) - tK, tau_meet(K, EK, [(p[1],)]) - tK, tau_meet(K, EK, [(p[0],), (p[1],)]) - tK)
                    core_prof[(len(R), tuple(sorted(prof[:2])) + (prof[2],), tuple(sorted(kp[:2])) + (kp[2],))] += 1
                    G = marked_graph(R, ER, set(P[0]), set(P[1]))
                    for j, (G2, _) in enumerate(rem_types):
                        if len(G2) == len(G) and iso.GraphMatcher(G, G2, node_match=lambda x, y: x['t'] == y['t']).is_isomorphic():
                            rem_count[j] += 1; break
                    else:
                        rem_types.append((G, (len(R), ER, P, prof))); rem_count[len(rem_types) - 1] += 1
            c1[(s, n, 'least cut', mincut, tuple(sorted(sizes))[:4])] += 1
    print("C1 (slack, n, 'least cut', size, sample of (side A size, side B size, attach A, attach B)) -> classes")
    for k, v in sorted(c1.items(), key=str): print("   ", k, v)
    print("C2 atoms (no nontrivial cut with <= 2 edges) by (n, m, slack, Q8):")
    for k, v in sorted(atoms.items()): print("   ", k, v)
    print(f"C3 remainder types (R with marked pairs, 1+2 split crossing edges): {len(rem_types)} distinct")
    for j, (G, info) in enumerate(rem_types): print("   type", j, "count", rem_count[j], "(|R|, edges, pairs, profile):", info)
    print("C3 (|R|, remainder profile [one-pair, one-pair, both], core profile [p, p, both]) -> count:", sorted(core_prof.items()))


if __name__ == '__main__':
    main()
