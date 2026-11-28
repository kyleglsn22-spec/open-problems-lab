"""One shard of the exhaustive search for 5-poles that can replace one F inside G52.

A hit is a 5-pole X with k < 17 vertices such that, for some ordering of its 5 dangling edges, no boundary
colouring of X lies in S (the colourings the rest of G52 can extend). Then G52 with one F swapped for X is a
bridgeless cubic graph on 35 + k < 52 vertices with no P-colouring, i.e. a new smallest counterexample candidate
(problem from Goedgebeur et al., arXiv:2608.10028; see README.md).

Setup (once, in this folder):  pip install python-sat networkx ; python3 colF.py ; python3 compl.py   (makes S1.pkl)
Then:  python3 shard5.py --selftest      (must print SELFTEST PASS)

A k-vertex 5-pole is a connected simple graph with max degree 3 and (3k - 5)/2 edges; each vertex of degree d
carries 3 - d dangling edges. Generate them with nauty's geng (k odd):

    geng -cq -D3 13 17:17 3/20 | python3 shard5.py 13 3 20 > logs/k13-03of20.json

(edges = (3k-5)/2: k=9 -> 11, k=11 -> 14, k=13 -> 17, k=15 -> 20.)  Every hit must be rechecked with verify.py.
"""
import sys, json, time, pickle, itertools, os
import networkx as nx

VERSION = "1"
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pcol import pcol_set  # noqa: E402

PERMS = list(itertools.permutations(range(5)))


def load_S():
    with open(os.path.join(HERE, "S1.pkl"), "rb") as f:
        return pickle.load(f)


def bridgeless_when_glued(edges, dang):
    """X glued to a 2-edge-connected stand-in for the rest of G52 (a 5-cycle hub) has no bridge."""
    H = nx.MultiGraph(edges)
    for i, d in enumerate(dang):
        H.add_edge(d, ("h", i))
        H.add_edge(("h", i), ("h", (i + 1) % 5))
    return nx.is_connected(H) and not any(True for _ in nx.bridges(nx.Graph(H))) \
        and H.number_of_edges() == nx.Graph(H).number_of_edges()


def test_pole(k, edges, dang, S):
    """Return the first dangling-edge order whose colourings avoid S, or None."""
    C = pcol_set(k, list(edges) + [(d, None) for d in dang])
    if not C:
        return "no-colouring"  # X itself has no P-colouring: report it, the glued graph is then a hit too
    for p in PERMS:
        if not any(tuple(c[p[i]] for i in range(5)) in S for c in C):
            return list(p)
    return None


def pole_from_graph(G):
    G = nx.convert_node_labels_to_integers(G)
    dang = [v for v in G for _ in range(3 - G.degree(v))]
    return G.number_of_nodes(), list(G.edges()), dang


def selftest(S):
    from multi import F
    f = F()
    ok = test_pole(f.n, f.edges, f.dang, S) is not None  # F itself must fit (that is G52)
    ok &= len(S) == 1740
    print("SELFTEST", "PASS" if ok else "FAIL")
    return ok


def main():
    S = load_S()
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(0 if selftest(S) else 1)
    k, res, mod = map(int, sys.argv[1:4])
    t0 = time.time()
    read = poles = tested = 0
    hits = []
    for line in sys.stdin:
        line = line.strip()
        if not line or line.startswith(">"):
            continue
        G = nx.from_graph6_bytes(line.encode())
        read += 1
        n, E, dang = pole_from_graph(G)
        if len(dang) != 5:
            continue
        poles += 1
        if not bridgeless_when_glued(E, dang):
            continue
        tested += 1
        r = test_pole(n, E, dang, S)
        if r is not None:
            h = {"graph6": line, "k": n, "dangling": dang, "order": r}
            hits.append(h)
            print(json.dumps({"HIT": h}), file=sys.stderr, flush=True)
    print(json.dumps({"script": "petersen-colouring/shard5.py", "version": VERSION, "k": k, "res": res,
                      "mod": mod, "graphs_read": read, "five_poles": poles, "tested_bridgeless": tested,
                      "hits": hits, "seconds": round(time.time() - t0, 1)}, indent=1))


if __name__ == "__main__":
    main()
