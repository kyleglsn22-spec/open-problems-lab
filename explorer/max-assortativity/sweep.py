import sys, json, networkx as nx
from maxr import max_assortativity, nearest_bound
n, m, s0, s1 = map(int, sys.argv[1:5])
for seed in range(s0, s1):
    G = nx.barabasi_albert_graph(n, m, seed=seed)
    ds = [d for _, d in G.degree()]
    out, _, _ = max_assortativity(ds)
    srt = sorted(ds, reverse=True)
    out.update(seed=seed, top5=srt[:5], r_near=nearest_bound(ds))
    print(json.dumps(out), flush=True)
