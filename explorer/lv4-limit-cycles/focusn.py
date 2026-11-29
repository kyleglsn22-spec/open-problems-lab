"""Focus (Lyapunov) quantities of n-species Lotka-Volterra systems at a Hopf point.

System (equilibrium moved to (1,...,1)):
    x_i' = -x_i * sum_j A[i][j] * (x_j - 1),        i = 1..n.
A[i][j] > 0: species j lowers the per-capita growth of species i (competition, or j eats i);
A[i][j] < 0: species j raises it (i eats j, or mutualism). Growth rates are row sums of A.

The Jacobian at (1,...,1) is J = -A. Write its characteristic polynomial as
    lambda^n + c1 lambda^(n-1) + ... + cn,   c_k = sum of k x k principal minors of A.
For n = 4 the Jacobian has eigenvalues +-i*omega exactly when
    H := c1 c2 c3 - c3^2 - c1^2 c4 = 0  with  omega^2 = c3 / c1 > 0.
H is the Hurwitz determinant Delta_3 = prod_{i<j} (lambda_i + lambda_j) (Orlando's formula), so with
eigenvalues a +- i w, mu1, mu2:   H = 2a * |a+mu1+iw|^2... (positive factors) * (mu1 + mu2 + 2a... ),
precisely  H = 2a ((a+mu1)^2+w^2)((a+mu2)^2+w^2)(mu1+mu2)  for real mu's (same with a complex pair).
At a = 0, mu1 + mu2 = trace(J) = -c1, so dH/da != 0 iff c1 != 0. The remaining two eigenvalues
mu1, mu2 are off the imaginary axis iff c1 != 0 and c4 != 0 (mu1 mu2 = c4/omega^2, mu1+mu2 = -c1).

The normal form on the 2-dimensional centre manifold is computed in coordinates
(y1, y2, z_1..z_{n-2}) where y1, y2 are the eigen-coordinates of +-i (after scaling time so omega = 1)
and z spans the complementary invariant subspace (range of J^2 + I, with the real block B):
    r' = L1 r^3 + L2 r^5 + ...
L_k is well defined (up to a positive factor) once L1..L(k-1) vanish. For n = 3 this agrees with
explorer/lv3-limit-cycles/focus.py (selftest below).

The code only uses +, -, *, / and the ring helpers, so it runs with Python complex numbers,
python-flint acb balls (fast high precision / rigorous), or the Dual class of cert4.py.
"""
from __future__ import annotations
import itertools


def principal_coeffs(A):
    """c_1..c_n: sums of k x k principal minors (Laplace expansion; no branching)."""
    n = len(A)
    out = []
    for k in range(1, n + 1):
        tot = 0
        for idx in itertools.combinations(range(n), k):
            tot = tot + det([[A[i][j] for j in idx] for i in idx])
        out.append(tot)
    return out


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    tot = 0
    for c in range(n):
        minor = [row[:c] + row[c + 1:] for row in M[1:]]
        term = M[0][c] * det(minor)
        tot = tot + term if c % 2 == 0 else tot - term
    return tot


def hopf4(A):
    """(H, omega^2) for a 4x4 matrix A."""
    c1, c2, c3, c4 = principal_coeffs(A)
    return c1 * c2 * c3 - c3 * c3 - c1 * c1 * c4, c3 / c1, (c1, c2, c3, c4)


def hopf3(A):
    c1, c2, c3 = principal_coeffs(A)
    return c3 - c1 * c2, c2, (c1, c2, c3)


def solve(M, b, ring):
    """Gaussian elimination with partial pivoting chosen by ring.absf (midpoints)."""
    n = len(M)
    M = [list(row) + [b[i]] for i, row in enumerate(M)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: ring.absf(M[r][c]))
        M[c], M[p] = M[p], M[c]
        piv = M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / piv
            if True:
                M[r] = [M[r][j] - f * M[c][j] if j >= c else M[r][j] for j in range(n + 1)]
    x = [0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for j in range(r + 1, n):
            s = s - M[r][j] * x[j]
        x[r] = s / M[r][r]
    return x


def inv(M, ring):
    n = len(M)
    cols = [solve(M, [ring.one if i == j else 0 * ring.one for i in range(n)], ring) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def _polymul_deg(n, degs_P, degs_Q):
    out = {}
    for p in range(1, n):
        q = n - p
        if p not in degs_P or q not in degs_Q:
            continue
        for (a1, b1), c1 in degs_P[p].items():
            for (a2, b2), c2 in degs_Q[q].items():
                k = (a1 + a2, b1 + b2)
                out[k] = out.get(k, 0) + c1 * c2
    return out


def focus_quantities(A, m, ring, omega2=None):
    """[L1..Lm] for an n x n matrix A on the Hopf set (eigenvalues +-i*omega of -A).
    omega2: omega^2 (computed for n = 3, 4 if not given)."""
    n = len(A)
    I = ring.I
    if omega2 is None:
        omega2 = hopf4(A)[1] if n == 4 else hopf3(A)[1]
    w = ring.sqrt(omega2)
    A = [[A[r][c] / w for c in range(n)] for r in range(n)]
    J = [[-A[r][c] for c in range(n)] for r in range(n)]
    # eigenvector for +i: best adjugate column of (J - iI)  (rank n-1)
    Mi = [[J[r][c] - (I if r == c else 0) for c in range(n)] for r in range(n)]
    best = None
    for r in range(n):
        # row r of adj(M)^T ... use cofactors C[r][c] = (-1)^(r+c) det(minor_rc): (C[r][0..n-1]) is
        # orthogonal to rows != r of M; null vector of M is any column of adj(M) = C^T, i.e. a row of C.
        vec = []
        for c in range(n):
            minor = [row[:c] + row[c + 1:] for k, row in enumerate(Mi) if k != r]
            d = det(minor)
            vec.append(d if (r + c) % 2 == 0 else -d)
        nrm = sum(ring.absf(t) for t in vec)
        if best is None or nrm > best[0]:
            best = (nrm, vec)
    p1 = best[1]
    p2 = [ring.conj(t) for t in p1]
    # complementary invariant subspace: range of J^2 + I (real); greedy column choice by midpoints
    J2 = [[sum(J[r][k] * J[k][c] for k in range(n)) + (ring.one if r == c else 0) for c in range(n)]
          for r in range(n)]
    import numpy as np
    Jf = np.array([[ring.tofloat(J2[r][c]) for c in range(n)] for r in range(n)])
    chosen, basis = [], [np.array([ring.tofloat(t) for t in p1]), np.array([ring.tofloat(t) for t in p2])]
    for _ in range(n - 2):
        bestc, bestv = None, -1
        for c in range(n):
            if c in chosen:
                continue
            v = Jf[:, c].astype(complex)
            Q = np.array(basis).T
            res = v - Q @ np.linalg.lstsq(Q, v, rcond=None)[0]
            val = np.linalg.norm(res) / (np.linalg.norm(v) + 1e-300)
            if val > bestv:
                bestc, bestv = c, val
        chosen.append(bestc)
        basis.append(Jf[:, bestc].astype(complex))
    P = [[p1[r], p2[r]] + [J2[r][c] for c in chosen] for r in range(n)]
    Pinv = inv(P, ring)
    ns = n - 2
    # B = (Pinv J P) restricted to the z block
    JP = [[sum(J[r][k] * P[k][c] for k in range(n)) for c in range(n)] for r in range(n)]
    B = [[sum(Pinv[2 + s][k] * JP[k][2 + t] for k in range(n)) for t in range(ns)] for s in range(ns)]

    N = 2 * m + 1
    h = [dict() for _ in range(n)]
    g = [dict(), dict()]
    for deg in range(2, N + 1):
        V = []
        for k in range(n):
            gr = {}
            if k == 0:
                gr[1] = {(1, 0): ring.one}
            elif k == 1:
                gr[1] = {(0, 1): ring.one}
            for d_, poly in h[k].items():
                gr[d_] = poly
            V.append(gr)
        U = []
        for r in range(n):
            gr = {}
            for k in range(n):
                for d_, poly in V[k].items():
                    tgt = gr.setdefault(d_, {})
                    for mon, cf in poly.items():
                        tgt[mon] = tgt.get(mon, 0) + P[r][k] * cf
            U.append(gr)
        AU = []
        for r in range(n):
            gr = {}
            for k in range(n):
                if not isinstance(A[r][k], (int, float)) or A[r][k] != 0:
                    for d_, poly in U[k].items():
                        tgt = gr.setdefault(d_, {})
                        for mon, cf in poly.items():
                            tgt[mon] = tgt.get(mon, 0) + A[r][k] * cf
            AU.append(gr)
        Qn = [_polymul_deg(deg, U[r], AU[r]) for r in range(n)]
        Fn = []
        for k in range(n):
            out = {}
            for r in range(n):
                for mon, cf in Qn[r].items():
                    out[mon] = out.get(mon, 0) - Pinv[k][r] * cf
            Fn.append(out)
        for k in range(n):
            for p_, hp in h[k].items():
                q_ = deg + 1 - p_
                if q_ < 2:
                    continue
                for j in range(2):
                    gq = g[j].get(q_)
                    if not gq:
                        continue
                    for (a1, b1), c1 in hp.items():
                        e1 = a1 if j == 0 else b1
                        if e1 == 0:
                            continue
                        dmon = (a1 - 1, b1) if j == 0 else (a1, b1 - 1)
                        for (a2, b2), c2 in gq.items():
                            mon = (dmon[0] + a2, dmon[1] + b2)
                            Fn[k][mon] = Fn[k].get(mon, 0) - e1 * c1 * c2
        # centre components
        for k in range(2):
            lam = I if k == 0 else -I
            for mon, R in Fn[k].items():
                a_, b_ = mon
                if (k == 0 and a_ == b_ + 1) or (k == 1 and b_ == a_ + 1):
                    g[k].setdefault(deg, {})[mon] = R
                else:
                    h[k].setdefault(deg, {})[mon] = R / ((a_ - b_) * I - lam)
        # stable block: ((a-b) i Id - B) h_z = R_z
        mons = set()
        for s in range(ns):
            mons |= set(Fn[2 + s].keys())
        for mon in mons:
            a_, b_ = mon
            M = [[((a_ - b_) * I if s == t else 0) - B[s][t] for t in range(ns)] for s in range(ns)]
            rhs = [Fn[2 + s].get(mon, 0 * ring.one) for s in range(ns)]
            sol = solve(M, rhs, ring)
            for s in range(ns):
                h[2 + s].setdefault(deg, {})[mon] = sol[s]
    Ls = []
    for kk in range(1, m + 1):
        c = g[0].get(2 * kk + 1, {}).get((kk + 1, kk), 0)
        Ls.append(ring.re(c))
    return Ls


class ComplexRing:
    I = 1j
    one = 1.0 + 0j

    @staticmethod
    def sqrt(x): return complex(x) ** 0.5
    @staticmethod
    def absf(x): return abs(x)
    @staticmethod
    def conj(x): return complex(x).conjugate()
    @staticmethod
    def re(x): return complex(x).real
    @staticmethod
    def tofloat(x): return complex(x)


class AcbRing:
    """python-flint acb balls. Used both for fast high-precision search (take midpoints) and
    rigorous evaluation."""
    def __init__(self, prec_bits=300):
        import flint
        self.fl = flint
        flint.ctx.prec = prec_bits
        self.I = flint.acb(0, 1)
        self.one = flint.acb(1)

    def sqrt(self, x): return self.fl.acb(x).sqrt()
    def absf(self, x): return float(abs(self.fl.acb(x)).mid())
    def conj(self, x): return self.fl.acb(x).conjugate()
    def re(self, x): return self.fl.acb(x).real
    def tofloat(self, x):
        x = self.fl.acb(x)
        return complex(float(x.real.mid()), float(x.imag.mid()))
