"""Forced vertices and job (b) (Theorem 7 / Conjecture F of README.md).

A vertex is FORCED in M if it lies in every maximum independent set (equivalently in no minimum transversal).
1. Enumerates all connected Q8-free members of class C with at most NMAX points, up to isomorphism, by adding one
   edge at a time (every connected edge set has a connected build order). With --noq8 it enumerates all of C instead,
   which must reproduce the census counts 9, 12, 70, 517, 6516 for n = 3..7, 8, 9, 10, 11 (TIGHT.md result 5).
2. For each class: slack s, number k of forced vertices. Checks
   F:  s >= 7 whenever k >= 3 and some gadget (u, a, b; edges uab, acd, bef or uab, acd, bcf on forced c, d, e, f) can be
       attached keeping the result in Q;
   F+: s >= 1 + min(2k, 6) whenever k >= 1.
usage: python3 forced_vertices.py NMAX [--noq8]
"""
import collections, itertools, os, sys
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, indep_at_least, alpha

NMAX = int(sys.argv[1]); NOQ8 = "--noq8" in sys.argv


def norm(E):
    V = sorted(set(v for e in E for v in e)); idx = {v: i for i, v in enumerate(V)}
    return len(V), tuple(sorted(tuple(sorted(idx[x] for x in e)) for e in E))


def graph(n, E):
    G = nx.Graph()
    for v in range(n): G.add_node(v, t=0)
    for i, e in enumerate(E):
        G.add_node(("e", i), t=1)
        for v in e: G.add_edge(v, ("e", i))
    return G


def enumerate_classes():
    level = [(3, ((0, 1, 2),))]; out = list(level)
    while level:
        buckets = collections.defaultdict(list); nxt = []
        for n, E in level:
            h = H(n + 2)
            for e in E: h.add(e)
            cands = set()
            for k in (1, 2, 3):
                if n + 3 - k > NMAX: continue
                for old in itertools.combinations(range(n), k):
                    cands.add(tuple(sorted(old + tuple(range(n, n + 3 - k)))))
            for f in cands:
                if not h.linear_ok(f) or not h.sparse_ok(f): continue
                h.add(f); ok = (NOQ8 or h.q8_ok(f)) and not has_f7(h); h.remove(f)
                if not ok: continue
                n2, E2 = norm(E + (f,)); G = graph(n2, E2)
                key = (n2, len(E2), nx.weisfeiler_lehman_graph_hash(G, node_attr="t", iterations=4))
                if any(nx.is_isomorphic(G, G2, node_match=lambda p, q: p["t"] == q["t"]) for G2 in buckets[key]): continue
                buckets[key].append(G); nxt.append((n2, E2))
        out += nxt; level = nxt
    return out


def forced(n, E, a):
    F = []
    for v in range(n):
        keep = [x for x in range(n) if x != v]; idx = {x: i for i, x in enumerate(keep)}
        if not indep_at_least(n - 1, [tuple(idx[x] for x in f) for f in E if v not in f], a): F.append(v)
    return F


def gadget_ok(n, E, extra):
    h = H(n + 3)
    for e in list(E) + extra:
        e = tuple(sorted(e))
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
        if not h.q8_ok(e): return False
    return not has_f7(h)


def attachable(n, E, F):
    u, a, b = n, n + 1, n + 2
    for c, d, f in itertools.permutations(F, 3):
        if d < f and gadget_ok(n, E, [(u, a, b), (a, c, d), (b, c, f)]): return True
    for c, d, e, f in itertools.permutations(F, 4):
        if c < d and e < f and c < e and gadget_ok(n, E, [(u, a, b), (a, c, d), (b, e, f)]): return True
    return False


def main():
    cl = enumerate_classes()
    print("classes by n:", sorted(collections.Counter(n for n, E in cl).items()))
    if NOQ8: return
    badF = badFp = 0; minF = 99; exc = {}
    for n, E in cl:
        a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a); F = forced(n, E, a); k = len(F)
        if k >= 1:
            exc[k] = min(exc.get(k, 99), s - 1 - min(2 * k, 6))
            if s < 1 + min(2 * k, 6): badFp += 1; print("F+ FAILS", n, E, F, s)
        if k >= 3 and attachable(n, E, F):
            minF = min(minF, s)
            if s < 7: badF += 1; print("F FAILS", n, E, F, s)
    print("F: least slack with an attachable all-forced gadget:", minF)
    print("F+: least s - 1 - min(2k,6) by k:", dict(sorted(exc.items())))
    print("ALL CHECKS OK" if badF == 0 and badFp == 0 else "CHECK FAILED")


if __name__ == "__main__":
    main()
