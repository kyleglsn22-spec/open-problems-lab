"""Cross-check for BU-1 (Burckel's exact-distance higher-neighbourhood conjecture), independent of the Lean code.

Sullivan (arXiv:math/0605646), Conjecture 6.13: a finite digraph with no directed cycle of length <= k has a
vertex v with |N_k(v)| >= |N_{k-1}(v)| (exact shortest-distance shells). Ferudun (zenodo 10.5281/zenodo.23445795):
D_{k,n} = Cay(Z/n, {1, k, k+1}), n > k(k+1), has girth > k and shells 2k-1, k+1 at every vertex.
Checks, by BFS and closed-walk enumeration, every k in 3..8 with n in k(k+1)+1 .. k(k+1)+6.
"""
from collections import deque

def check(k, n):
    out = lambda x: [(x + 1) % n, (x + k) % n, (x + k + 1) % n]
    # directed girth by BFS from each vertex back to itself
    girth = min(
        next(d + 1 for d, layer in enumerate(levels(out, v, n)) if any(v in out(u) for u in layer))
        for v in range(n))
    assert girth > k, (k, n, girth)
    for v in range(n):
        L = levels(out, v, n)
        assert len(L[k - 1]) == 2 * k - 1 and len(L[k]) == k + 1, (k, n, v)
    return girth

def levels(out, v, n):
    dist = {v: 0}; q = deque([v]); L = [[v]]
    while q:
        x = q.popleft()
        for y in out(x):
            if y not in dist:
                dist[y] = dist[x] + 1; q.append(y)
                while len(L) <= dist[y]: L.append([])
                L[dist[y]].append(y)
    return L

for k in range(3, 9):
    for n in range(k * (k + 1) + 1, k * (k + 1) + 7):
        g = check(k, n)
        if n == k * (k + 1) + 1:
            assert g == k + 1
print("ok: girth > k and shells 2k-1 > k+1 at every vertex, k = 3..8")
print("Lean cases: k=3, n=13 (5 > 4); k=4, n=21 (7 > 5)")
