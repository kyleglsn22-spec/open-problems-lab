"""One shard of the exhaustive search for asymmetric unstable graphs (Mizzi's current conjecture).

Usage (needs nauty's geng on PATH; `pip install networkx`, optionally `pip install pynauty` for speed):

    geng -cq 10 7/40 | python3 shard.py 10 7 40 > logs/n10-07of40.json

Reads connected graphs (graph6, one per line) on stdin and keeps the ones that are non-bipartite,
vertex-determining (no two vertices with the same neighbourhood) and asymmetric (|Aut G| = 1). For each of those it
tests instability: G is unstable iff |Aut(G x K2)| > 2 |Aut G|, i.e. > 2 here. Every asymmetric unstable graph is
reported as a hit, with its cycle lengths and whether it has C_k and C_2k for some odd k. A hit WITHOUT that cycle
pair is a counterexample to Mizzi's current conjecture (arXiv:2603.27559 v3/v4).

Run `python3 shard.py --selftest` first: it must print SELFTEST PASS.
"""
import sys, json, time
import networkx as nx

VERSION = "1"

try:
    from pynauty import Graph as _NG, autgrp as _autgrp

    def aut_size(G, cap=None):
        idx = {v: i for i, v in enumerate(G)}
        g = _NG(len(idx), adjacency_dict={idx[v]: [idx[w] for w in G[v]] for v in G})
        _, s1, s2, _, _ = _autgrp(g)
        return round(s1 * 10 ** s2)
    BACKEND = "pynauty"
except ImportError:
    from networkx.algorithms.isomorphism import GraphMatcher

    def aut_size(G, cap=None):
        c = 0
        for _ in GraphMatcher(G, G).isomorphisms_iter():
            c += 1
            if cap is not None and c > cap:
                break
        return c
    BACKEND = "networkx"


def double_cover(G):
    return nx.tensor_product(G, nx.complete_graph(2))


def is_unstable(G):
    a = aut_size(G)
    return aut_size(double_cover(G), cap=2 * a) > 2 * a


def cycle_info(G):
    L = sorted({len(c) for c in nx.simple_cycles(G)})
    n = G.number_of_nodes()
    pair = any(k in L and 2 * k in L for k in range(3, n + 1, 2))
    return L, pair


def classify(G):
    """None if filtered out, 'asym' if asymmetric but stable, else a hit dict."""
    n = G.number_of_nodes()
    if not nx.is_connected(G) or nx.is_bipartite(G):
        return None
    if len({frozenset(G[v]) for v in G}) < n:
        return None
    if aut_size(G, cap=1) > 1:
        return None
    if aut_size(double_cover(G), cap=2) <= 2:
        return "asym"
    L, pair = cycle_info(G)
    return {"graph6": nx.to_graph6_bytes(G, header=False).decode().strip(), "cycles": L,
            "has_Ck_C2k": pair, "COUNTEREXAMPLE": not pair}


def selftest():
    ok = True
    # Mizzi v4 example: C6 plus a vertex joined to an antipodal pair; |Aut G| = 4, |Aut(G x K2)| = 16.
    M = nx.cycle_graph(6); M.add_edges_from([(6, 0), (6, 3)])
    ok &= aut_size(M) == 4 and aut_size(double_cover(M)) == 16 and is_unstable(M)
    # The Petersen graph is stable: |Aut(P x K2)| = 240 = 2 * 120.
    P = nx.petersen_graph()
    ok &= aut_size(P) == 120 and not is_unstable(P)
    # An asymmetric 6-vertex graph must pass the asymmetry filter.
    A = nx.Graph([(0, 1), (1, 2), (2, 3), (3, 4), (2, 4), (1, 5), (4, 5)])
    ok &= aut_size(A) == 1
    # Every 7-vertex graph in the networkx atlas: no asymmetric unstable graph (matches atlas.py).
    hits = [classify(nx.convert_node_labels_to_integers(G)) for G in nx.graph_atlas_g()
            if G.number_of_nodes() == 7 and nx.is_connected(G)]
    ok &= not any(isinstance(h, dict) for h in hits)
    print("SELFTEST", "PASS" if ok else "FAIL", "backend", BACKEND)
    return ok


def main():
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(0 if selftest() else 1)
    n, res, mod = map(int, sys.argv[1:4])
    t0 = time.time()
    read = kept = stable = 0
    hits = []
    for line in sys.stdin:
        line = line.strip()
        if not line or line.startswith(">"):
            continue
        G = nx.from_graph6_bytes(line.encode())
        read += 1
        r = classify(G)
        if r is None:
            continue
        kept += 1
        if r == "asym":
            stable += 1
        else:
            hits.append(r)
            print(json.dumps({"hit": r}), file=sys.stderr, flush=True)
    print(json.dumps({"script": "unstable-asymmetric/shard.py", "version": VERSION, "backend": BACKEND,
                      "n": n, "res": res, "mod": mod, "graphs_read": read,
                      "asymmetric_candidates": kept, "asymmetric_stable": stable,
                      "asymmetric_unstable": len(hits),
                      "counterexamples": sum(h["COUNTEREXAMPLE"] for h in hits), "hits": hits,
                      "seconds": round(time.time() - t0, 1)}, indent=1))


if __name__ == "__main__":
    main()
