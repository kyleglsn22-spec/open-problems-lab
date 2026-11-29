"""Rigorous certificate for a weak focus of order k (ball arithmetic, python-flint).

Input: a sign pattern, a 3x3 matrix A (decimal strings), the order k, and the list of
k entries of A that are treated as unknowns (all other entries are frozen at the given
exact decimals).

We prove with the Krawczyk test that inside a small box around the given unknowns
there is exactly one point where
    D - S*T = 0  (Hopf: eigenvalues +-i*omega)  and  L1 = ... = L(k-1) = 0,
that the Jacobian of these k equations w.r.t. the k unknowns is invertible on the box
(so the zero is transversal), and that on the whole box
    S > 0, the third eigenvalue -T is nonzero, every entry has the sign the ecological
    pattern requires, and L_k != 0.
By the standard Hopf/Bautin unfolding argument (see README), such a point gives k small
limit cycles for nearby parameters (k-1 from the focus quantities, one more from moving
off the Hopf surface), all with the same sign pattern.

Forward-mode derivatives are carried by the Dual class (value + gradient, all acb balls),
so the Jacobian enclosure over the box is rigorous.
"""
import sys, json, argparse
import flint
from flint import acb, arb, acb_mat
from focus import focus_quantities, char_coeffs


class Dual:
    __slots__ = ('v', 'g')

    def __init__(self, v, g):
        self.v = v
        self.g = g

    @staticmethod
    def lift(x, n):
        if isinstance(x, Dual):
            return x
        return Dual(acb(x), [acb(0)] * n)

    def _n(self):
        return len(self.g)

    def __add__(self, o):
        o = Dual.lift(o, self._n())
        return Dual(self.v + o.v, [a + b for a, b in zip(self.g, o.g)])
    __radd__ = __add__

    def __neg__(self):
        return Dual(-self.v, [-a for a in self.g])

    def __sub__(self, o):
        return self + (-Dual.lift(o, self._n()))

    def __rsub__(self, o):
        return Dual.lift(o, self._n()) - self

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

    def __rtruediv__(self, o):
        return Dual.lift(o, self._n()) / self


class DualRing:
    def __init__(self, n):
        self.n = n
        self.I = Dual(acb(0, 1), [acb(0)] * n)
        self.one = Dual(acb(1), [acb(0)] * n)

    def sqrt(self, x):
        r = x.v.sqrt()
        return Dual(r, [a / (2 * r) for a in x.g])

    def absf(self, x):
        return float(abs(x.v).mid())

    def gt(self, a, b):
        return a > b

    def conj(self, x):
        return Dual(x.v.conjugate(), [a.conjugate() for a in x.g])

    def re(self, x):
        return Dual(acb(x.v.real), [acb(a.real) for a in x.g])

    def inv3(self, M):
        # adjugate / determinant, all in Dual arithmetic
        m = M
        C = [[None] * 3 for _ in range(3)]
        for r in range(3):
            for c in range(3):
                rr = [x for x in range(3) if x != r]
                cc = [x for x in range(3) if x != c]
                minor = m[rr[0]][cc[0]] * m[rr[1]][cc[1]] - m[rr[0]][cc[1]] * m[rr[1]][cc[0]]
                C[r][c] = minor if (r + c) % 2 == 0 else -minor
        det = m[0][0] * C[0][0] + m[0][1] * C[0][1] + m[0][2] * C[0][2]
        return [[C[c][r] / det for c in range(3)] for r in range(3)]


def equations(A_vals, unknowns, x, k, want_next=True):
    """x: list of k values (acb balls) for the unknown entries.  Returns Dual list
    [hopf, L1..L(k-1)] and the Dual L_k (if want_next)."""
    n = len(unknowns)
    A = [[Dual.lift(acb(A_vals[i][j]), n) for j in range(3)] for i in range(3)]
    for t, (i, j) in enumerate(unknowns):
        g = [acb(0)] * n
        g[t] = acb(1)
        A[i][j] = Dual(acb(x[t]), g)
    T, S, D = char_coeffs(A)
    R = DualRing(n)
    Ls = focus_quantities(A, k, R)
    eq = [D - S * T] + Ls[:k - 1]
    return eq, Ls[k - 1], (T, S, D)


def ball(mid_str, rad):
    return arb(mid_str) + arb(0, rad)


def krawczyk(A_strs, unknowns, k, rad_exp, prec_bits, sign_pattern):
    flint.ctx.prec = prec_bits
    n = k
    assert len(unknowns) == n
    A_vals = [[arb(x) for x in row] for row in A_strs]
    mid = [A_vals[i][j] for (i, j) in unknowns]
    rad = arb(10) ** (-rad_exp)
    # Newton polish at the midpoint (non-rigorous, just to centre the box).
    for _ in range(6):
        eq, _, _ = equations(A_vals, unknowns, mid, k, False)
        F = acb_mat([[e.v] for e in eq])
        J = acb_mat([[e.g[c] for c in range(n)] for e in eq])
        dx = J.solve(F)
        mid = [arb((acb(mid[t]) - dx[t, 0]).real.mid()) for t in range(n)]
    # approximate inverse at midpoint
    eq, _, _ = equations(A_vals, unknowns, mid, k, False)
    Fm = acb_mat([[e.v] for e in eq])
    Jm = acb_mat([[acb(e.g[c].mid()) for c in range(n)] for e in eq])
    C = Jm.inv()
    C = acb_mat([[acb(C[r, c].real.mid()) for c in range(n)] for r in range(n)])
    # box
    X = [mid[t] + arb(0, 1) * rad for t in range(n)]
    eqX, LkX, (TX, SX, DX) = equations(A_vals, unknowns, X, k, True)
    JX = acb_mat([[e.g[c] for c in range(n)] for e in eqX])
    Id = acb_mat([[1 if r == c else 0 for c in range(n)] for r in range(n)])
    Xc = acb_mat([[acb(X[t] - mid[t])] for t in range(n)])
    K = acb_mat([[acb(mid[t])] for t in range(n)]) - C * Fm + (Id - C * JX) * Xc
    inside = all(
        (K[t, 0].real - mid[t]).abs_upper() < rad and abs(K[t, 0].imag).abs_upper() < rad
        for t in range(n))
    # side conditions on the whole box
    A_box = [[A_vals[i][j] for j in range(3)] for i in range(3)]
    for t, (i, j) in enumerate(unknowns):
        A_box[i][j] = X[t]
    def sign_ok(x, sg):
        if sg > 0:
            return x > 0
        if sg < 0:
            return x < 0
        return x == 0          # absent interaction: must be exactly zero (frozen)
    signs_ok = all(sign_ok(A_box[i][j], sign_pattern[i][j]) for i in range(3) for j in range(3))
    S_ok = SX.v.real > 0
    T_ok = (TX.v.real > 0) or (TX.v.real < 0)
    Lk_re = LkX.v.real
    Lk_ok = (Lk_re > 0) or (Lk_re < 0)
    return {
        'krawczyk_inside': bool(inside),
        'signs_ok': bool(signs_ok), 'S_positive': bool(S_ok), 'T_nonzero': bool(T_ok),
        'Lk_nonzero': bool(Lk_ok), 'Lk': Lk_re.str(10), 'T': TX.v.real.str(10),
        'box_radius': '1e-%d' % rad_exp, 'prec_bits': prec_bits,
        'midpoint': [m.str(60) for m in mid],
        'certified': bool(inside and signs_ok and S_ok and T_ok and Lk_ok),
    }


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('candidate', help='JSON file: {"pattern": [[...]], "A": [[str]], "order": k, "unknowns": [[i,j],...]}')
    ap.add_argument('--rad', type=int, default=30)
    ap.add_argument('--prec', type=int, default=600)
    a = ap.parse_args()
    c = json.load(open(a.candidate))
    res = krawczyk(c['A'], [tuple(u) for u in c['unknowns']], c['order'], a.rad, a.prec, c['pattern'])
    print(json.dumps(res, indent=1))
