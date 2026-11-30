"""Cross-check for CNG-1 (Kempton-Zaitzeff-Muthuprakash Cheeger Nordhaus-Gaddum conjecture), independent of the Lean code.

h(G) = min over nonempty proper X of cut(X) / min(vol X, vol X^c), exact rationals (0/0 read as 0).
Checks h(K_n) against h(K_3 v E_{n-3}) for 4 <= n <= 14 by brute force, compares h(K_3 v E_{n-3}) with the
closed formula of arXiv:2606.12751v1 (section 4.1), and lists the n where K_n violates Conjecture 1
(complement of K_n is edgeless, h = 0). Expected violators: n = 5, 7, 9, 13 (Ozdemir, zenodo 23685915).
"""
from fractions import Fraction as F
from itertools import combinations
from math import ceil, floor

def h(n, adj):
    V = range(n)
    deg = [sum(adj(u, v) for v in V if v != u) for u in V]
    best = None
    for r in range(1, n):
        for X in combinations(V, r):
            S = set(X)
            cut = sum(adj(u, v) for u in S for v in V if v not in S)
            m = min(sum(deg[u] for u in S), sum(deg[u] for u in V if u not in S))
            q = F(cut, m) if m else F(0)
            best = q if best is None or q < best else best
    return best

def formula(n):  # K_3 v E_{n-3}, as printed
    if n % 3 == 1:
        return F(2 + (n - 3) // 3 + 2 * ceil(F(2 * (n - 3), 3)), n - 1 + 3 * ceil(F(2 * (n - 3), 3)))
    if n % 3 == 2:
        return F(2 + ceil(F(n - 3, 3)) + 2 * floor(F(2 * (n - 3), 3)), n - 1 + 3 * floor(F(2 * (n - 3), 3)))
    return F(5 * n - 9, 9 * n - 21)

viol = []
for n in range(4, 15):
    hk = h(n, lambda u, v: 1)
    he = h(n, lambda u, v: int(u != v and (u < 3 or v < 3)))
    print(f"n={n}: h(K_n)={hk}, h(K3vE)={he}, formula={formula(n)}")
    if hk > he:
        viol.append(n)
print("violators:", viol)
assert viol == [5, 7, 9, 13]
