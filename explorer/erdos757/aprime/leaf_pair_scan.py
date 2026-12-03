"""Scan of slack-7 classes for "a forced LEAF together with two forced points sharing an edge" (Erdős #757, hard-core thread).

Target: no connected slack-7 member of Q (Q8-free class C, connected) with >= 3 forced points has BOTH
  (L) a forced point of degree 1 (a leaf), and
  (P) two forced points lying in a common edge.
Enumerates every connected Q8-free member of C with at most NMAX points (as forced_vertices.py does, edge by edge, up to
isomorphism), keeps the ones of A-slack 3n+m-9tau = 7 with >= 3 forced points, and records L, P and the cell (n, m, tau).
Helpers inQ / tau / forced from atom3c_eq7.py re-check every kept class (independent route to the forced set).

usage: python3 leaf_pair_scan.py NMAX|eM [NPROC]   (eM = at most M edges, any number of points)
"""
import sys, os, collections, itertools, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
EDGES = None
if sys.argv[1].startswith("e"):   # "e10": cap the number of EDGES at 10 (points up to 2*10+1) instead of the points
    EDGES = int(sys.argv[1][1:]); NMAX = 2 * EDGES + 1
else: NMAX = int(sys.argv[1])
NPROC = int(sys.argv[2]) if len(sys.argv) > 2 else 4
sys.argv = [sys.argv[0], str(NMAX)]
import networkx as nx
import forced_vertices as fv
import atom3c_eq7 as eq
from aprime_core import H, has_f7, alpha


def evaluate(item):
    n, E = item
    if (3 * n + len(E) - 7) % 9: return None      # slack 7 needs 3n + m = 7 mod 9
    a = alpha(n, E); m = len(E); t = n - a; s = 3 * n + m - 9 * t
    if s != 7: return None
    F = fv.forced(n, E, a)
    if len(F) < 3: return (n, m, t, 0, None, None, None)
    assert eq.inQ(n, list(E)) and sorted(F) == eq.forced(n, list(E)) and eq.tau(n, list(E)) == t
    deg = collections.Counter(v for e in E for v in e)
    leaves = [v for v in F if deg[v] == 1]
    pairs = [(p, q) for p, q in itertools.combinations(F, 2) if any(p in e and q in e for e in E)]
    return (n, m, t, 1, tuple(F), leaves, pairs, E)


def main():
    t0 = time.time()
    level = [(3, ((0, 1, 2),))]; allc = list(level)
    classes_by_n = collections.Counter(); cells = collections.defaultdict(lambda: [0, 0, 0, 0])  # slack7, k>=3, L, P
    flagged = []
    pool = Pool(NPROC)

    def absorb(items):
        for r in pool.imap_unordered(evaluate, items, chunksize=64):
            if r is None: continue
            n, m, t, big = r[:4]
            c = cells[(n, m, t)]; c[0] += 1
            if not big: continue
            c[1] += 1
            F, leaves, pairs, E = r[4], r[5], r[6], r[7]
            if leaves: c[2] += 1
            if pairs: c[3] += 1
            if leaves and pairs:
                flagged.append((n, m, t, E, F, leaves, pairs))
                print("FLAG", n, m, t, E, F, leaves, pairs, flush=True)

    absorb(level)
    edge_level = 1
    while level and (EDGES is None or edge_level < EDGES):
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
                h.add(f); ok = h.q8_ok(f) and not has_f7(h); h.remove(f)
                if not ok: continue
                n2, E2 = fv.norm(E + (f,)); G = fv.graph(n2, E2)
                key = (n2, len(E2), nx.weisfeiler_lehman_graph_hash(G, node_attr="t", iterations=4))
                if any(nx.is_isomorphic(G, G2, node_match=lambda p, q: p["t"] == q["t"]) for G2 in buckets[key]): continue
                buckets[key].append(G); nxt.append((n2, E2))
        edge_level += 1
        for n, E in nxt: classes_by_n[n] += 1
        absorb(nxt); level = nxt
        print("# edge level", edge_level, "new classes", len(nxt), "elapsed %.0fs" % (time.time() - t0), flush=True)
    classes_by_n[3] += 1
    print("connected Q8-free classes by n:", sorted(classes_by_n.items()))
    print("cell (n, m, tau): slack-7 classes, with >=3 forced, with a forced leaf, with a forced pair in an edge")
    for k in sorted(cells): print("CELL", k, *cells[k])
    print("FLAGGED (leaf and pair both):", len(flagged))
    print("total elapsed %.0fs" % (time.time() - t0))


if __name__ == "__main__":
    main()
