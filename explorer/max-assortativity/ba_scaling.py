import sys, json, time, numpy as np, networkx as nx
from maxr import rank_bound, max_assortativity
for n in [1000, 3000, 10000, 30000, 100000]:
    rs = []; ex = []
    for seed in range(int(sys.argv[1])):
        ds = [d for _, d in nx.barabasi_albert_graph(n, 3, seed=seed).degree()]
        rs.append(rank_bound(ds))
        if seed < 2 and n <= 30000:
            ex.append(max_assortativity(ds)[0]['r_max'])
    rs = np.array(rs)
    print(json.dumps(dict(n=n, seeds=len(rs), rank_bound_median=round(float(np.median(rs)),4), q10=round(float(np.quantile(rs,0.1)),4), q90=round(float(np.quantile(rs,0.9)),4), frac_below_0_3=float((rs<0.3).mean()), exact_first2=[round(x,4) for x in ex])), flush=True)
