#!/usr/bin/env python3
"""Alm-Mack setup: networkx barabasi_albert_graph(1000, 3); Xulvi-Brunet-Sokolov greedy
rewiring towards positive r; compare with the exact maximum (maxr.py)."""
import sys, json, random, time
import networkx as nx
from maxr import max_assortativity, capacity_bound, assortativity_from_edges

def xbs_positive(G, steps, rng):
    G = G.copy(); E = list(G.edges())
    for _ in range(steps):
        i, j = rng.randrange(len(E)), rng.randrange(len(E))
        (a, b), (c, d) = E[i], E[j]
        if len({a, b, c, d}) < 4: continue
        ns = sorted([a, b, c, d], key=lambda x: G.degree(x))
        n1, n2, n3, n4 = ns
        if G.has_edge(n1, n2) or G.has_edge(n3, n4): continue
        G.remove_edge(a, b); G.remove_edge(c, d)
        G.add_edge(n1, n2); G.add_edge(n3, n4)
        E[i] = (n1, n2); E[j] = (n3, n4)
    return G

if __name__ == "__main__":
    n, m, s0, s1 = map(int, sys.argv[1:5])
    for seed in range(s0, s1):
        G = nx.barabasi_albert_graph(n, m, seed=seed)
        degseq = [G.degree(v) for v in range(n)]
        out, _, _ = max_assortativity(degseq)
        rng = random.Random(seed)
        H = xbs_positive(G, 200000, rng)
        out.update(seed=seed, dmax=max(degseq), r0=nx.degree_assortativity_coefficient(G),
                   r_xbs_200k=nx.degree_assortativity_coefficient(H),
                   r_cap_bound=capacity_bound(degseq))
        print(json.dumps(out), flush=True)
