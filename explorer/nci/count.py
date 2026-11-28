"""Deterministic criterion: if every point is marked by at most d lines, an admissible T has
#secants(T) <= d*|T|. Lower-bound #secants by an LP over trace distributions (n_j = #lines with trace j).
Find the smallest prime p and window [k, 2k-2] where LP_min(s) > d*s for every s in the window."""
import sys
import numpy as np
from scipy.optimize import linprog
from medsat import wmin

def lpmin(p, s):
    J = min(p, s)
    # variables n_0..n_J
    c = np.array([0, 0] + [1] * (J - 1), float)
    A = np.array([[1] * (J + 1), list(range(J + 1)), [j * (j - 1) for j in range(J + 1)]], float)
    b = np.array([p * p + p, s * (p + 1), s * (s - 1)], float)
    r = linprog(c, A_eq=A, b_eq=b, bounds=[(0, None)] * (J + 1), method='highs')
    return r.fun if r.status == 0 else float('inf')

def primes(a, b):
    return [n for n in range(a, b) if n > 1 and all(n % q for q in range(2, int(n ** .5) + 1))]

if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for p in primes(lo, hi):
        w = wmin(p); d = w + 1
        ok = None
        cache = {}
        f = lambda s: cache.setdefault(s, lpmin(p, s))
        for k in range(p + 1, p * p // 2):
            if all(f(s) > d * s for s in range(k, 2 * k - 1)):
                ok = k; break
            if k > 12 * p: break
        print(p, w, d, ok, flush=True)
