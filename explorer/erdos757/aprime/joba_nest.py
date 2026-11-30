"""Job (a), idea-seat on-call 28, requests N1 and N2 (Hypothesis NEST).

For every slack-1 Q8-free class of the near-tight log with 17 or 19 points (with or without leaves): does it contain,
as an induced subgraph, a 14-point block (12 edges, tau 6, connected) or a connected slack-1 member on 10 points
(7 edges, tau 4) or 12 points (10 edges, tau 5)? For each core found: the number of edges meeting both the core and
the rest, and how many core points they use.
usage: python3 joba_nest.py
"""
import collections, itertools, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.argv = [sys.argv[0], '0']
from aprime_core import alpha
from pendant_leafpair import near_tight_slack1

CORES = {14: (12, 6, 'block'), 10: (7, 4, 'slack1-10'), 12: (10, 5, 'slack1-12')}


def connected(S, E):
    S = list(S); seen = {S[0]}; ch = True
    while ch:
        ch = False
        for e in E:
            if set(e) & seen and not set(e) <= seen: seen |= set(e); ch = True
    return seen == set(S)


def subsets(n, k):
    return np.array([sum(1 << v for v in c) for c in itertools.combinations(range(n), k)], dtype=np.int64)


cache = {}; bestc = collections.Counter()
st = collections.Counter(); neither = []; cross = collections.Counter()
for n, E in near_tight_slack1():
    if n not in (17, 19): continue
    d = collections.Counter(v for e in E for v in e); leafy = min(d[v] for v in range(n)) < 2
    em = np.array([sum(1 << v for v in e) for e in E], dtype=np.int64)
    found = set(); best = None
    for k, (mk, tk, name) in CORES.items():
        if (n, k) not in cache: cache[(n, k)] = subsets(n, k)
        S = cache[(n, k)]
        cnt = np.zeros(len(S), dtype=np.int64)
        for m_ in em: cnt += ((S & m_) == m_)
        for s_ in S[cnt == mk]:
            pts = [v for v in range(n) if (int(s_) >> v) & 1]; idx = {v: i for i, v in enumerate(pts)}
            Ein = [e for e in E if set(e) <= set(pts)]
            if not connected(pts, Ein): continue
            if k - alpha(k, [tuple(idx[v] for v in e) for e in Ein]) != tk: continue
            found.add(name)
            X = [e for e in E if set(e) & set(pts) and not set(e) <= set(pts)]
            used = {v for e in X for v in e if v in pts}
            cross[(name, len(X), len(used))] += 1
            if best is None or (len(X), len(used)) < best[:2]: best = (len(X), len(used), name)
    key = ('leafy' if leafy else 'leafless', n, 'block' in found, bool(found & {'slack1-10', 'slack1-12'}))
    st[key] += 1
    if not found: neither.append((n, E))
    else: bestc[(n, best)] += 1
print("(leafy?, n, has induced block, has induced slack-1 10/12-pt core) -> classes:")
for k, c in sorted(st.items()): print("   ", k, c)
print("cores by (type, #edges meeting core and rest, #core points they use):", sorted(cross.items()))
print("per class, the core with fewest crossing edges: (n, (#crossing edges, #core points used, type)) ->", sorted(bestc.items()))
print(f"neither: {len(neither)}")
for x in neither[:10]: print("   ", x)
