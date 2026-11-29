"""Focus (Lyapunov) quantities of 3-species Lotka-Volterra systems at a Hopf point.

System (equilibrium moved to (1,1,1)):
    x_i' = -x_i * sum_j A[i][j] * (x_j - 1),        i = 1, 2, 3.
A[i][j] > 0 means species j lowers the per-capita growth of species i
(competition, or j eats i); A[i][j] < 0 means j helps i (i eats j).
Growth rates are the row sums of A.

At (1,1,1) the Jacobian is -A. With T = tr A, S = sum of 2x2 principal minors,
D = det A, the Jacobian has eigenvalues +-i*sqrt(S) exactly when D = S*T, S > 0.
The third eigenvalue is -T.

We compute the Poincare-Dulac normal form restricted to the centre manifold:
    r' = L1 r^3 + L2 r^5 + ...    (after scaling time so that omega = 1)
Lk is well defined (up to a positive factor) once L1..L(k-1) vanish.

Works with any number type that supports +,-,*,/ and complex values:
Python complex (fast exploration), mpmath.mpc (high precision), or
python-flint acb (rigorous balls), via the `ring` argument.
"""

from __future__ import annotations


def char_coeffs(A):
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    T = a + e + i
    S = a * e + a * i + e * i - b * d - c * g - f * h
    D = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    return T, S, D


def _polymul_deg(P, Q, n, degs_P, degs_Q):
    """Degree-n part of P*Q where P, Q are dicts {(a,b): coeff} graded by degree."""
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


def focus_quantities(A, m, ring, return_P=False):
    """Return [L1, ..., Lm] for the matrix A (3x3, entries in `ring` numbers).

    ring: object with .I (imaginary unit), .sqrt, .zero, .one, .re (real part).
    A must lie (numerically) on the Hopf surface D = S*T, S > 0.
    """
    I = ring.I
    T, S, D = char_coeffs(A)
    w = ring.sqrt(S)
    # Scale time so omega = 1: A -> A / w.
    A = [[A[r][c] / w for c in range(3)] for r in range(3)]
    T = T / w
    J = [[-A[r][c] for c in range(3)] for r in range(3)]
    lam = [I, -I, -T]

    # Eigenvector of J for eigenvalue mu: cross product of two rows of (J - mu I).
    def eigvec(mu):
        M = [[J[r][c] - (mu if r == c else 0) for c in range(3)] for r in range(3)]
        best = None
        for (r1, r2) in ((0, 1), (0, 2), (1, 2)):
            u, v = M[r1], M[r2]
            x = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
            nrm = sum(ring.absf(t) for t in x)
            if best is None or ring.gt(nrm, best[0]):
                best = (nrm, x)
        return best[1]

    p1 = eigvec(I)
    p2 = [ring.conj(t) for t in p1]
    p3 = eigvec(-T)
    P = [[p1[r], p2[r], p3[r]] for r in range(3)]
    Pinv = ring.inv3(P)

    N = 2 * m + 1
    # h[k][deg] = {(a,b): coeff}; v_k = y_k + h_k(y1, y2) on y3 = 0.
    h = [dict() for _ in range(3)]
    g = [dict(), dict()]
    for n in range(2, N + 1):
        # V_k graded polys: degree 1 part y_k (k<2), plus h_k degrees 2..n-1
        V = []
        for k in range(3):
            gr = {}
            if k == 0:
                gr[1] = {(1, 0): ring.one}
            elif k == 1:
                gr[1] = {(0, 1): ring.one}
            for d_, poly in h[k].items():
                gr[d_] = poly
            V.append(gr)
        # U = P V (graded)
        U = []
        for r in range(3):
            gr = {}
            for k in range(3):
                for d_, poly in V[k].items():
                    tgt = gr.setdefault(d_, {})
                    for mon, cf in poly.items():
                        tgt[mon] = tgt.get(mon, 0) + P[r][k] * cf
            U.append(gr)
        # AU
        AU = []
        for r in range(3):
            gr = {}
            for k in range(3):
                for d_, poly in U[k].items():
                    tgt = gr.setdefault(d_, {})
                    for mon, cf in poly.items():
                        tgt[mon] = tgt.get(mon, 0) + A[r][k] * cf
            AU.append(gr)
        Qn = [_polymul_deg(None, None, n, U[r], AU[r]) for r in range(3)]
        Qn = [{mon: -cf for mon, cf in q.items()} for q in Qn]
        # F_n = Pinv Q_n
        Fn = []
        for k in range(3):
            out = {}
            for r in range(3):
                for mon, cf in Qn[r].items():
                    out[mon] = out.get(mon, 0) + Pinv[k][r] * cf
            Fn.append(out)
        # Dh . g, degree n
        for k in range(3):
            for p_, hp in h[k].items():
                for q_, gq0 in ((q, None) for q in range(2, n)):
                    if p_ + q_ - 1 != n:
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
        # solve homological equation
        for k in range(3):
            for mon, R in Fn[k].items():
                a_, b_ = mon
                if k == 0 and a_ == b_ + 1:
                    g[0].setdefault(n, {})[mon] = R
                elif k == 1 and b_ == a_ + 1:
                    g[1].setdefault(n, {})[mon] = R
                else:
                    div = (a_ - b_) * I - lam[k]
                    h[k].setdefault(n, {})[mon] = R / div
    Ls = []
    for kk in range(1, m + 1):
        c = g[0].get(2 * kk + 1, {}).get((kk + 1, kk), 0)
        Ls.append(ring.re(c))
    if return_P:
        return Ls, P
    return Ls


# ---------- number rings ----------
class ComplexRing:
    import cmath as _cm

    I = 1j
    one = 1.0 + 0j

    @staticmethod
    def sqrt(x):
        return complex(x) ** 0.5

    @staticmethod
    def absf(x):
        return abs(x)

    @staticmethod
    def gt(a, b):
        return a > b

    @staticmethod
    def conj(x):
        return complex(x).conjugate()

    @staticmethod
    def re(x):
        return complex(x).real

    @staticmethod
    def inv3(M):
        import numpy as np

        return np.linalg.inv(np.array(M, dtype=complex)).tolist()


class MpRing:
    def __init__(self, dps=60):
        import mpmath

        self.mp = mpmath
        mpmath.mp.dps = dps
        self.I = mpmath.mpc(0, 1)
        self.one = mpmath.mpc(1)

    def sqrt(self, x):
        return self.mp.sqrt(x)

    def absf(self, x):
        return abs(x)

    def gt(self, a, b):
        return a > b

    def conj(self, x):
        return self.mp.conj(x)

    def re(self, x):
        return self.mp.re(x)

    def inv3(self, M):
        Inv = self.mp.inverse(self.mp.matrix(M))
        return [[Inv[r, c] for c in range(3)] for r in range(3)]


class ArbRing:
    """Rigorous ball arithmetic via python-flint (acb)."""

    def __init__(self, prec_bits=400):
        import flint

        self.fl = flint
        flint.ctx.prec = prec_bits
        self.I = flint.acb(0, 1)
        self.one = flint.acb(1)

    def sqrt(self, x):
        return self.fl.acb(x).sqrt()

    def absf(self, x):
        return abs(self.fl.acb(x)).mid()

    def gt(self, a, b):
        return float(a) > float(b)

    def conj(self, x):
        return self.fl.acb(x).conjugate()

    def re(self, x):
        return self.fl.acb(x).real

    def inv3(self, M):
        Mm = self.fl.acb_mat(M)
        Inv = Mm.inv()
        return [[Inv[r, c] for c in range(3)] for r in range(3)]


def hopf_complete(A, idx=(0, 2)):
    """Solve D = S*T for the entry A[idx] (D - S*T is quadratic in any one entry? it is
    at most quadratic); return the list of real roots (as floats via numpy)."""
    import numpy as np

    r, c = idx
    vals = []
    for t in (0.0, 1.0, -1.0, 2.0):
        B = [row[:] for row in A]
        B[r][c] = t
        T, S, D = char_coeffs(B)
        vals.append(D - S * T)
    coeffs = np.polyfit([0.0, 1.0, -1.0, 2.0], vals, 3)
    roots = np.roots(coeffs)
    return [float(z.real) for z in roots if abs(z.imag) < 1e-12]
