import sys, json, random, networkx as nx
from maxr import max_assortativity, rank_bound
rng = random.Random(int(sys.argv[1])); N = int(sys.argv[2])
worst = []
for t in range(N):
    kind = rng.choice(['gnp', 'ba', 'plaw', 'two'])
    n = rng.randint(6, 300)
    if kind == 'gnp': G = nx.gnp_random_graph(n, rng.uniform(0.02, 0.6), seed=rng.randint(0, 10**9)); ds = [d for _, d in G.degree() if d > 0]
    elif kind == 'ba': G = nx.barabasi_albert_graph(n, rng.randint(1, min(6, n - 1)), seed=rng.randint(0, 10**9)); ds = [d for _, d in G.degree()]
    elif kind == 'two':
        a, b = rng.randint(1, n - 1), rng.randint(1, n - 1); k = rng.randint(1, n - 1)
        ds = [a] * k + [b] * (n - k)
        if sum(ds) % 2: ds[0] += 1
    else:
        tau = rng.uniform(2.0, 4.0)
        ds = [min(n - 1, int(rng.randint(1, 3) * (1 - rng.random()) ** (-1 / (tau - 1)))) for _ in range(n)]
        if sum(ds) % 2: ds[0] += 1
    if len(ds) < 3 or len(set(ds)) < 2 or not nx.is_graphical(ds): continue
    out, _, _ = max_assortativity(ds, time_limit=60)
    rb = rank_bound(ds)
    assert rb >= out['r_max'] - 1e-9, (ds, rb, out)
    worst.append((rb - out['r_max'], kind, len(ds), sorted(ds, reverse=True)[:12], out['r_max'], rb))
worst.sort(reverse=True)
import collections
by = collections.defaultdict(list)
for w in worst: by[w[1]].append(w[0])
for k, v in by.items(): v.sort(); print(k, len(v), "median gap %.2g  90pct %.2g  max %.2g" % (v[len(v)//2], v[int(len(v)*0.9)], v[-1]))
for w in worst[:3]: print(json.dumps(w))
print("count", len(worst))
