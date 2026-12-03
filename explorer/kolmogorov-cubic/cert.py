"""Rigorous certificate (interval arithmetic, python-flint arb/acb) that a planar cubic
Kolmogorov system has a weak focus of order k at (1,1) with the transversality needed for
k small limit cycles:
  - Krawczyk test: the box X (6 unknown parameters; the other 2 fixed exactly) contains a
    unique exact zero of (L_1, ..., L_{k-1}), and the Jacobian of (L_1..L_{k-1}) w.r.t. the
    unknowns is invertible on X (so the rank condition holds);
  - L_k has constant nonzero sign on X;  a2 != 0 on X.
Then the trace perturbation plus perturbing L_{k-1}, ..., L_1 in turn gives k limit cycles.
Usage: python3 cert.py <point.pkl> <k> [rad_exp] [prec_bits]
"""
import sys, pickle, json
import flint
from flint import arb, acb, acb_mat
sys.path.insert(0, '../lv4-limit-cycles')
from cert4 import Dual, DualRing
from focus2 import focus_quantities


def equations(fixed, unknowns, x, k):
    n = len(unknowns)
    R = DualRing(n)
    p = [Dual.lift(acb(v), n) for v in fixed]
    for t, idx in enumerate(unknowns):
        g = [acb(0)] * n; g[t] = acb(1)
        p[idx] = Dual(acb(x[t]), g)
    L = focus_quantities(p, k, I=R.I, conj=R.conj, re=R.re)
    return L[:k - 1], L[k - 1], p


def choose_unknowns(vals, k):
    import numpy as np
    from scipy.linalg import qr
    eq, _, _ = equations(vals, list(range(8)), vals, k)
    Jn = np.array([[float(e.g[c].real.mid()) for c in range(8)] for e in eq])
    Jn = Jn / np.abs(Jn).max(axis=1, keepdims=True)
    _, _, piv = qr(Jn, pivoting=True)
    return sorted(int(c) for c in piv[:k - 1])


def certify(vals_str, k, rad_exp, prec, fixed_override=None):
    flint.ctx.prec = prec
    vals = [arb(s) for s in vals_str]
    unk = choose_unknowns(vals, k)
    if fixed_override:
        for i, q in fixed_override.items():
            vals[i] = arb(flint.fmpq(*q))
    n = k - 1
    mid = [vals[i] for i in unk]
    for _ in range(8):   # Newton polish at full precision
        eq, _, _ = equations(vals, unk, mid, k)
        F = acb_mat([[e.v] for e in eq]); J = acb_mat([[e.g[c] for c in range(n)] for e in eq])
        dx = J.solve(F)
        mid = [arb((acb(mid[t]) - dx[t, 0]).real.mid()) for t in range(n)]
    fixed = list(vals)
    for t, i in enumerate(unk):
        fixed[i] = mid[t]
    eq, _, _ = equations(fixed, unk, mid, k)
    Fm = acb_mat([[e.v] for e in eq])
    Jm = acb_mat([[acb(e.g[c].mid()) for c in range(n)] for e in eq])
    C = Jm.inv()
    C = acb_mat([[acb(C[r, c].real.mid()) for c in range(n)] for r in range(n)])
    rad = arb(10) ** (-rad_exp)
    X = [mid[t] + arb(0, 1) * rad for t in range(n)]
    eqX, LkX, pX = equations(fixed, unk, X, k)
    JX = acb_mat([[e.g[c] for c in range(n)] for e in eqX])
    Id = acb_mat([[1 if r == c else 0 for c in range(n)] for r in range(n)])
    Xc = acb_mat([[acb(X[t] - mid[t])] for t in range(n)])
    K = acb_mat([[acb(mid[t])] for t in range(n)]) - C * Fm + (Id - C * JX) * Xc
    inside = all((K[t, 0].real - mid[t]).abs_upper() < rad and abs(K[t, 0].imag).abs_upper() < rad for t in range(n))
    Lk = LkX.v.real
    a2 = pX[1].v.real
    res = dict(unknowns=unk, inside=inside, Lk_sign=(1 if Lk > 0 else -1 if Lk < 0 else 0),
               Lk=Lk.str(10, radius=False), a2_nonzero=bool(a2 > 0 or a2 < 0),
               box_center=[m.str(60, radius=False) for m in mid],
               fixed=[f.str(60, radius=False) if i not in unk else None for i, f in enumerate(fixed)],
               fixed_exact=[f.mid().str(radius=False, more=True) if i not in unk else None for i, f in enumerate(fixed)])
    res['certified'] = bool(inside and res['Lk_sign'] != 0 and res['a2_nonzero'])
    return res


if __name__ == "__main__":
    vals = json.load(open(sys.argv[1])) if sys.argv[1].endswith('.json') else pickle.load(open(sys.argv[1], 'rb'))
    k = int(sys.argv[2])
    rad_exp = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    prec = int(sys.argv[4]) if len(sys.argv) > 4 else 800
    fo = None
    if len(sys.argv) > 5:   # e.g. 3=-24/25,7=27/25
        fo = {}
        for item in sys.argv[5].split(','):
            i, q = item.split('=')
            a, b = q.split('/')
            fo[int(i)] = (int(a), int(b))
    r = certify(vals, k, rad_exp, prec, fo)
    for key, v in r.items():
        print(key, v)
