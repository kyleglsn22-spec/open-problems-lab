"""Find a Hopf point (weak focus of order 1) for a sign pattern and write a cert.py candidate.

A certified order-1 focus (D - S*T = 0 with nonzero derivative in the unknown entry, S > 0, L1 != 0) gives
one limit cycle for nearby parameters with the same signs (classical Hopf theorem). This script is used for the
"which 3-species patterns can oscillate" classification (ledger/lv3-which-webs-cycle.md).

    python3 hopf_witness.py '<pattern json>' out.json [--seed N]
    python3 cert.py out.json --rad 25 --prec 300
"""
import sys, json, random, argparse
import mpmath
from focus import char_coeffs, focus_quantities, MpRing

mpmath.mp.dps = 80


def hopf_fn(A):
    T, S, D = char_coeffs(A)
    return D - S * T, S


def find(s, rng, tries=4000):
    offd = [(i, j) for i in range(3) for j in range(3) if i != j and s[i][j] != 0]
    for _ in range(tries):
        A = [[mpmath.mpf(0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                if s[i][j] != 0:
                    A[i][j] = s[i][j] * mpmath.mpf(10) ** mpmath.mpf(rng.uniform(-1.3, 1.3))
        A[0][0] = mpmath.mpf(1)
        for (i, j) in offd:                        # scan one entry's magnitude for a sign change of D - S*T
            def f(t, i=i, j=j):
                B = [r[:] for r in A]
                B[i][j] = s[i][j] * mpmath.exp(t)
                h, S = hopf_fn(B)
                return h, S
            grid = [mpmath.mpf(k) / 4 for k in range(-24, 25)]
            vals = [f(t) for t in grid]
            for (t0, (h0, S0)), (t1, (h1, S1)) in zip(zip(grid, vals), zip(grid[1:], vals[1:])):
                if S0 > 0 and S1 > 0 and h0 * h1 < 0:
                    t = mpmath.findroot(lambda u: f(u)[0], (t0, t1), solver='anderson')
                    B = [r[:] for r in A]
                    B[i][j] = s[i][j] * mpmath.exp(t)
                    h, S = hopf_fn(B)
                    if S <= 0:
                        continue
                    L1 = focus_quantities(B, 1, MpRing(80))[0]
                    return B, (i, j), L1
    return None


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('pattern')
    ap.add_argument('out')
    ap.add_argument('--seed', type=int, default=1)
    a = ap.parse_args()
    s = json.loads(a.pattern)
    r = find(s, random.Random(a.seed))
    if r is None:
        print('NO HOPF POINT FOUND'); sys.exit(1)
    B, u, L1 = r
    json.dump({'pattern': s, 'A': [[mpmath.nstr(x, 70) for x in row] for row in B], 'order': 1,
               'unknowns': [list(u)]}, open(a.out, 'w'))
    print('Hopf point found; unknown', u, 'L1 =', mpmath.nstr(mpmath.re(L1) if isinstance(L1, mpmath.mpc) else L1, 8))
