"""How the PG(2,q) certificates were found (needs numpy + scipy; floating point, exploration only).

For a crossing node T = A ⊔ B (sizes a >= b, a < k <= a+b) the line types (x, y) = (|A∩l|, |B∩l|) satisfy the
moment equations  sum 1 = n, sum x = (q+1)a, sum x(x-1) = a(a-1), the same for y, sum xy = ab,  and the budgets
  #A-secants <= d a,  #B-secants <= d b,  #A-secants + #B-secants + #{x = y = 1} <= d (a+b).
If this LP is infeasible the sizes (a, b) are impossible. `closure` builds the set of sizes reachable bottom-up
(a + b from reachable a, b whose LP is feasible); if it stops below k, the window [k, 2k-2] is never crossed.
`certs` solves the dual for each pair, rounds it to a small rational certificate and keeps a short list.
usage: python3 pg_lp.py q d        e.g. 61 12 (works, k = 146), 59 12 (fails), 73 13 (old one-set method)"""
import sys, numpy as np
from fractions import Fraction as Fr
from functools import lru_cache
from scipy.optimize import linprog

q, d = int(sys.argv[1]), int(sys.argv[2])
n, r = q * q + q + 1, q + 1
PTS = [(x, y) for x in range(r + 1) for y in range(r + 1 - x)]

def f(x, y): return (x >= 2) + (y >= 2) + (x == 1 and y == 1)

def moments(a, b):
    A = [[1] * len(PTS), [x for x, y in PTS], [x * (x - 1) for x, y in PTS], [y for x, y in PTS],
         [y * (y - 1) for x, y in PTS], [x * y for x, y in PTS]]
    return A, [n, a * r, a * (a - 1), b * r, b * (b - 1), a * b]

@lru_cache(None)
def feasible(a, b):
    A, rhs = moments(a, b)
    Aub = [[int(x >= 2) for x, y in PTS], [int(y >= 2) for x, y in PTS], [f(x, y) for x, y in PTS]]
    res = linprog([0] * len(PTS), A_ub=Aub, b_ub=[d * a, d * b, d * (a + b)], A_eq=A, b_eq=rhs,
                  bounds=(0, None), method='highs')
    return res.status == 0

def closure(M):
    cl, changed = {0, 1}, True
    while changed:
        changed = False
        for s in range(2, M + 1):
            if s not in cl and any(a in cl and s - a in cl and feasible(a, s - a) for a in range((s + 1) // 2, s)):
                cl.add(s); changed = True
    return cl

def cert(a, b):
    """Dual: z >= 0 (sum 1), u free, with z.[x>=2, y>=2, f] - u.(moment row) >= 0 on every type; margin > 0."""
    c = -np.array([-d * a, -d * b, -d * (a + b), n, a * r, a * (a - 1), b * r, b * (b - 1), a * b], float)
    Aub = [[-int(x >= 2), -int(y >= 2), -f(x, y), 1, x, x * (x - 1), y, y * (y - 1), x * y] for x, y in PTS]
    res = linprog(c, A_ub=Aub, b_ub=[0] * len(PTS), A_eq=[[1, 1, 1, 0, 0, 0, 0, 0, 0]], b_eq=[1],
                  bounds=[(0, None)] * 3 + [(None, None)] * 6, method='highs')
    if res.status != 0 or -res.fun <= 1e-9: return None
    for den in [24, 48, 72, 96, 144, 240, 480, 1440]:
        z = [Fr(v).limit_denominator(den) for v in res.x]
        ok = all(z[0] * (x >= 2) + z[1] * (y >= 2) + z[2] * f(x, y) >= z[3] + z[4] * x + z[5] * x * (x - 1) + z[6] * y
                 + z[7] * y * (y - 1) + z[8] * x * y for x, y in PTS)
        marg = z[3] * n + z[4] * a * r + z[5] * a * (a - 1) + z[6] * b * r + z[7] * b * (b - 1) + z[8] * a * b \
            - d * (z[0] * a + z[1] * b + z[2] * (a + b))
        if ok and marg > 0: return z

if __name__ == '__main__':
    cl = closure(5 * q)
    k = min(s for s in range(2, 5 * q) if s not in cl)
    if any(s in cl for s in range(k, 2 * k - 1)):
        print(f"q={q} d={d}: sizes reach past {k} (reachable max {max(cl)}): method fails"); sys.exit()
    print(f"q={q} d={d}: reachable sizes are exactly [0,{k-1}]; window k = {k}")
    lib = []
    for a in range(1, k):
        for b in range(0, a + 1):
            if a + b < k: continue
            def ex(z): return z[3] * n + z[4] * a * r + z[5] * a * (a - 1) + z[6] * b * r + z[7] * b * (b - 1) \
                + z[8] * a * b > d * (z[0] * a + z[1] * b + z[2] * (a + b))
            if not any(ex(z) for z in lib):
                z = cert(a, b); assert z is not None, (a, b); lib.append(z)
    print(f"{len(lib)} certificates (z1, z2, z3, u0..u5):")
    for z in lib: print("  ", [str(v) for v in z])
