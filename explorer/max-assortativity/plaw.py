import sys, json, random, numpy as np, networkx as nx
from maxr import max_assortativity, rank_bound
def plaw_seq(n, tau, kmin, rng):
    while True:
        # discrete power law P(k) ~ k^-tau, k>=kmin, cut at n-1
        u = np.array([rng.random() for _ in range(n)])
        ds = np.floor(kmin * (1 - u) ** (-1 / (tau - 1))).astype(int)
        ds = np.minimum(ds, n - 1)
        ds = list(map(int, ds))
        if sum(ds) % 2: ds[0] += 1
        if nx.is_graphical(ds): return ds
n = int(sys.argv[1]); tau = float(sys.argv[2]); kmin = int(sys.argv[3]); s0, s1 = int(sys.argv[4]), int(sys.argv[5])
for s in range(s0, s1):
    rng = random.Random(s); ds = plaw_seq(n, tau, kmin, rng)
    out, _, _ = max_assortativity(ds)
    rb = rank_bound(ds)
    print(json.dumps(dict(n=n, tau=tau, kmin=kmin, seed=s, dmax=max(ds), r_max=round(out['r_max'],6), r_rank=round(rb,6), gap=round(rb-out['r_max'],6), sec=out['seconds'])), flush=True)
