"""Cross-check for SA-1 (Santos's dual-diameter question), independent of the Lean code.

M7 (Ferudun, zenodo 10.5281/zenodo.23072344, Theorem 1.1(a)): triangles on {0..6}
012 014 035 036 045 123 235 245 246 346.
Checks: pure, all 7 vertices used, 1-skeleton connected, every vertex link a path (>= 1 edge) or a
cycle (found by graph search, not taken from the paper), boundary edges exist, Euler characteristic
-1, and the dual graph has diameter 5 with 012-346 the only pair at distance 5. Santos asked for
diameter <= n - 3 = 4.
"""
from collections import deque
from itertools import combinations

T = [frozenset(map(int, s)) for s in "012 014 035 036 045 123 235 245 246 346".split()]
n = 7
assert all(len(t) == 3 for t in T) and set().union(*T) == set(range(n))

edges = {frozenset(e) for t in T for e in combinations(t, 2)}
def connected(vs, adj):
    vs = set(vs); start = next(iter(vs)); seen = {start}; q = [start]
    while q:
        x = q.pop()
        for y in adj(x):
            if y in vs and y not in seen: seen.add(y); q.append(y)
    return seen == vs
assert connected(range(n), lambda x: [y for y in range(n) if frozenset((x, y)) in edges])

for v in range(n):
    lv = {w for e in edges if v in e for w in e if w != v}
    le = [t - {v} for t in T if v in t]
    deg = {w: sum(w in e for e in le) for w in lv}
    assert le and connected(lv, lambda x: [w for e in le if x in e for w in e if w != x])
    assert all(d in (1, 2) for d in deg.values())
    kind = "cycle" if all(d == 2 for d in deg.values()) else "path"
    assert kind == "path" or len(lv) >= 3
    print(f"lk({v}) is a {kind} on {len(lv)} vertices")

cnt = {e: sum(e <= t for t in T) for e in edges}
assert set(cnt.values()) <= {1, 2}
bnd = sorted(tuple(sorted(e)) for e in edges if cnt[e] == 1)
assert bnd and n - len(edges) + len(T) == -1
print("boundary edges:", bnd)

adj = {s: [t for t in T if len(s & t) == 2] for s in T}
def bfs(s):
    d = {s: 0}; q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in d: d[y] = d[x] + 1; q.append(y)
    return d
far = [(s, t, d) for s in T for t, d in bfs(s).items()]
assert all(len(bfs(s)) == len(T) for s in T)
diam = max(d for _, _, d in far)
pairs = {frozenset((s, t)) for s, t, d in far if d == diam}
assert diam == 5 and pairs == {frozenset((frozenset({0, 1, 2}), frozenset({3, 4, 6})))}
print(f"dual diameter {diam} > n - 3 = {n - 3}; only pair: 012-346")
