"""Rigorous certificate for a weak focus of order k in a 4-species Lotka-Volterra web
(ball arithmetic, python-flint), the 4-species analogue of explorer/lv3-limit-cycles/cert.py.

Input JSON: {"pattern": 4x4 signs, "A": 4x4 decimal strings, "order": k, "unknowns": [[i,j],...]}
("unknowns" optional: if absent, k entries are chosen by column pivoting on the Jacobian).

With the other entries frozen at the given exact decimals, the Krawczyk test proves that inside a small
box around the given unknowns there is exactly one point where
    H = c1 c2 c3 - c3^2 - c1^2 c4 = 0      (eigenvalues +-i omega, omega^2 = c3/c1)   and
    L1 = ... = L(k-1) = 0,
and that every Jacobian of these k equations w.r.t. the k unknowns over the box is invertible
(rank condition for the unfolding). On the whole box it also checks:
    omega^2 = c3/c1 > 0, c1 != 0 and c4 != 0  (the other two eigenvalues are off the imaginary axis,
    and dH/da != 0 by Orlando's formula, so H may replace the real part a of the critical pair),
    every entry has the sign the ecological pattern requires (zeros stay exactly zero),
    and L_k != 0.
Bautin/Hopf unfolding on the 2-dimensional centre manifold then gives k small limit cycles for
nearby parameters with the same sign pattern (see README).
"""
import sys, os, json, argparse
import flint
from flint import acb, arb, acb_mat
from focusn import focus_quantities, hopf4

class Dual:
    __slots__ = ('v', 'g')
    def __init__(self, v, g):
        self.v = v; self.g = g
    @staticmethod
    def lift(x, n):
        if isinstance(x, Dual):
            return x
        return Dual(acb(x), [acb(0)] * n)
    def _n(self): return len(self.g)
    def __add__(self, o):
        o = Dual.lift(o, self._n())
        return Dual(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
    __radd__ = __add__
    def __neg__(self): return Dual(-self.v, [-a for a in self.g])
    def __sub__(self, o): return self + (-Dual.lift(o, self._n()))
    def __rsub__(self, o): return Dual.lift(o, self._n()) - self
    def __mul__(self, o):
        if not isinstance(o, Dual):
            o = acb(o)
            return Dual(self.v * o, [a * o for a in self.g])
        return Dual(self.v * o.v, [a * o.v + self.v * b for a, b in zip(self.g, o.g)])
    __rmul__ = __mul__
    def __truediv__(self, o):
        if not isinstance(o, Dual):
            o = acb(o)
            return Dual(self.v / o, [a / o for a in self.g])
        inv = 1 / o.v
        val = self.v * inv
        return Dual(val, [(a - val * b) * inv for a, b in zip(self.g, o.g)])
    def __rtruediv__(self, o): return Dual.lift(o, self._n()) / self

class DualRing:
    def __init__(self, n):
        self.n = n
        self.I = Dual(acb(0, 1), [acb(0)] * n)
        self.one = Dual(acb(1), [acb(0)] * n)
    def sqrt(self, x):
        r = x.v.sqrt()
        return Dual(r, [a / (2 * r) for a in x.g])
    def absf(self, x):
        x = Dual.lift(x, self.n)
        return float(abs(x.v).mid())
    def conj(self, x): return Dual(x.v.conjugate(), [a.conjugate() for a in x.g])
    def re(self, x): return Dual(acb(x.v.real), [acb(a.real) for a in x.g])
    def tofloat(self, x):
        x = Dual.lift(x, self.n)
        return complex(float(x.v.real.mid()), float(x.v.imag.mid()))

def equations(A_vals, unknowns, x, k):
    n = len(unknowns)
    A = [[Dual.lift(acb(A_vals[i][j]), n) for j in range(4)] for i in range(4)]
    for t, (i, j) in enumerate(unknowns):
        g = [acb(0)] * n; g[t] = acb(1)
        A[i][j] = Dual(acb(x[t]), g)
    H, w2, cs = hopf4(A)
    Ls = focus_quantities(A, k, DualRing(n), omega2=w2)
    return [H] + Ls[:k - 1], Ls[k - 1], w2, cs

def choose_unknowns(A_vals, pattern, k):
    """Column pivoting on the Jacobian of (H, L1..L(k-1)) w.r.t. all free entries (at the midpoint)."""
    import numpy as np
    free = [(i, j) for i in range(4) for j in range(4) if pattern[i][j] != 0]
    x = [A_vals[i][j] for (i, j) in free]
    eq, _, _, _ = equations(A_vals, free, x, k)
    Jn = np.array([[float(e.g[c].real.mid()) for c in range(len(free))] for e in eq])
    Jn = Jn / (np.abs(Jn).max(axis=1, keepdims=True) + 1e-300)
    from scipy.linalg import qr
    _, _, piv = qr(Jn, pivoting=True)
    return [free[p] for p in piv[:k]]

def krawczyk(A_strs, unknowns, k, rad_exp, prec_bits, pattern):
    flint.ctx.prec = prec_bits
    n = k
    A_vals = [[arb(x) for x in row] for row in A_strs]
    if unknowns is None:
        unknowns = choose_unknowns(A_vals, pattern, k)
    assert len(unknowns) == n
    mid = [A_vals[i][j] for (i, j) in unknowns]
    rad = arb(10) ** (-rad_exp)
    for _ in range(6):
        eq, _, _, _ = equations(A_vals, unknowns, mid, k)
        F = acb_mat([[e.v] for e in eq])
        J = acb_mat([[e.g[c] for c in range(n)] for e in eq])
        dx = J.solve(F)
        mid = [arb((acb(mid[t]) - dx[t, 0]).real.mid()) for t in range(n)]
    eq, _, _, _ = equations(A_vals, unknowns, mid, k)
    Fm = acb_mat([[e.v] for e in eq])
    Jm = acb_mat([[acb(e.g[c].mid()) for c in range(n)] for e in eq])
    C = Jm.inv()
    C = acb_mat([[acb(C[r, c].real.mid()) for c in range(n)] for r in range(n)])
    X = [mid[t] + arb(0, 1) * rad for t in range(n)]
    eqX, LkX, w2X, (c1X, c2X, c3X, c4X) = equations(A_vals, unknowns, X, k)
    JX = acb_mat([[e.g[c] for c in range(n)] for e in eqX])
    Id = acb_mat([[1 if r == c else 0 for c in range(n)] for r in range(n)])
    Xc = acb_mat([[acb(X[t] - mid[t])] for t in range(n)])
    K = acb_mat([[acb(mid[t])] for t in range(n)]) - C * Fm + (Id - C * JX) * Xc
    inside = all((K[t, 0].real - mid[t]).abs_upper() < rad and abs(K[t, 0].imag).abs_upper() < rad
                 for t in range(n))
    A_box = [[A_vals[i][j] for j in range(4)] for i in range(4)]
    for t, (i, j) in enumerate(unknowns):
        A_box[i][j] = X[t]
    def sign_ok(x, sg):
        if sg > 0: return x > 0
        if sg < 0: return x < 0
        return x == 0
    signs_ok = all(sign_ok(A_box[i][j], pattern[i][j]) for i in range(4) for j in range(4))
    nz = lambda z: bool((z.v.real > 0) or (z.v.real < 0))
    w2_ok = bool(w2X.v.real > 0)
    Lk_re = LkX.v.real
    # the other two eigenvalues: mu1 + mu2 = -c1, mu1 mu2 = c4 / omega^2 (both stable iff c1 > 0, c4 > 0)
    return {
        'krawczyk_inside': bool(inside), 'signs_ok': bool(signs_ok), 'omega2_positive': w2_ok,
        'c1_nonzero': nz(c1X), 'c4_nonzero': nz(c4X), 'Lk_nonzero': bool((Lk_re > 0) or (Lk_re < 0)),
        'Lk': Lk_re.str(10), 'c1': c1X.v.real.str(8), 'c4': c4X.v.real.str(8), 'omega2': w2X.v.real.str(8),
        'transverse_eigs_stable': bool((c1X.v.real > 0) and (c4X.v.real > 0)),
        'unknowns': [list(u) for u in unknowns], 'box_radius': '1e-%d' % rad_exp, 'prec_bits': prec_bits,
        'midpoint': [m.str(60) for m in mid],
        'certified': bool(inside and signs_ok and w2_ok and nz(c1X) and nz(c4X) and ((Lk_re > 0) or (Lk_re < 0))),
    }

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('candidate')
    ap.add_argument('--rad', type=int, default=30)
    ap.add_argument('--prec', type=int, default=700)
    a = ap.parse_args()
    c = json.load(open(a.candidate))
    unk = [tuple(u) for u in c['unknowns']] if c.get('unknowns') else None
    res = krawczyk(c['A'], unk, c['order'], a.rad, a.prec, c['pattern'])
    print(json.dumps(res, indent=1))
