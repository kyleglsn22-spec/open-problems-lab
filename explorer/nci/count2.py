"""LP criterion for a linear space with v points, L lines, all of size n, r lines per point.
w = least w with C(w,2) >= n-1, d = ceil(L*w/v). Window [k,2k-2] needs LPmin(s) > d*s for all s in it."""
import sys, math
import numpy as np
from scipy.optimize import linprog

def wmin(n):
    w = 2
    while w * (w - 1) // 2 < n - 1: w += 1
    return w

def lpmin(v, L, n, r, s):
    J = min(n, s)
    c = np.array([0, 0] + [1] * (J - 1), float)
    A = np.array([[1] * (J + 1), list(range(J + 1)), [j * (j - 1) for j in range(J + 1)]], float)
    b = np.array([L, s * r, s * (s - 1)], float)
    res = linprog(c, A_eq=A, b_eq=b, bounds=[(0, None)] * (J + 1), method='highs')
    return res.fun if res.status == 0 else float('inf')

def best(v, L, n, r):
    w = wmin(n); d = math.ceil(L * w / v)
    cache = {}
    f = lambda s: cache.setdefault(s, lpmin(v, L, n, r, s))
    for k in range(n + 1, 14 * n):
        if all(f(s) > d * s for s in range(k, 2 * k - 1)):
            return w, d, k
    return w, d, None

ppow = [q for q in range(2, 140) if len({f for f in range(2, q + 1) if q % f == 0 and all(f % g for g in range(2, f))}) == 1]
for q in ppow:
    if q < 40: continue
    ag = best(q * q, q * q + q, q, q + 1)
    pg = best(q * q + q + 1, q * q + q + 1, q + 1, q + 1)
    print(q, 'AG', ag, q**3 + 2*q*q + 2 if ag[2] else '-', '| PG', pg, (q*q+q+1)*(q+2)+2 if pg[2] else '-', flush=True)
