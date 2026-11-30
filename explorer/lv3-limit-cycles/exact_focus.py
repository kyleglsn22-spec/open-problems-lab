"""Exact (symbolic) focus quantities for 3-species Lotka-Volterra at a Hopf point.

Same algorithm as focus.py (normal form on the centre manifold), but every number is an
exact element of the field K = Q(params)(W) with W^2 = -S, where S is the sum of the 2x2
principal minors of A.  So W = i*omega and the Jacobian -A has eigenvalues W, -W, -T.
Time is NOT rescaled (focus.py rescales to omega = 1); that only multiplies L_k by a
positive factor.

Element representation: (N0 + N1 W) / (c * prod_j f_j^{e_j}) where N0, N1 are fmpq_mpoly in
the parameters and the f_j are registered polynomial factors.  Every factor we ever divide
by is a *norm* N0^2 + S N1^2 of a nonzero element, or S itself, so on the region S > 0 every
registered factor is positive wherever it is nonzero.  Hence sign(L_k) = sign(numerator of
Re g_k) there, and the zero set of L_k is the zero set of that numerator minus the zero
sets of the registered factors.

Usage (as a library): see slice_E.py.
"""

from __future__ import annotations

import flint

REDUCE = True


class Field:
    def __init__(self, ctx, S):
        self.ctx = ctx
        self.S = S  # polynomial (fmpq_mpoly)
        self.factors = []  # list of fmpq_mpoly (monic-ish irreducibles)
        self.zero_poly = ctx.constant(0)
        self.one_poly = ctx.constant(1)

    # register an irreducible factor, return its index
    def reg(self, f):
        for i, g in enumerate(self.factors):
            if g == f or g == -f:
                return i
        self.factors.append(f)
        return len(self.factors) - 1

    def elt(self, n0, n1=None, den=None):
        return Elt(self, n0, n1 if n1 is not None else self.zero_poly, dict(den or {}))

    def const(self, c):
        return self.elt(self.ctx.constant(c))

    def W(self):
        return self.elt(self.zero_poly, self.one_poly)


def _pw(f, e):
    r = None
    for _ in range(e):
        r = f if r is None else r * f
    return r


class Elt:
    __slots__ = ("F", "n0", "n1", "den")

    def __init__(self, F, n0, n1, den):
        self.F, self.n0, self.n1, self.den = F, n0, n1, den

    def is_zero(self):
        return self.n0 == 0 and self.n1 == 0

    def _align(self, other):
        F = self.F
        keys = set(self.den) | set(other.den)
        e = {k: max(self.den.get(k, 0), other.den.get(k, 0)) for k in keys}
        a0, a1, b0, b1 = self.n0, self.n1, other.n0, other.n1
        for k in keys:
            da = e[k] - self.den.get(k, 0)
            db = e[k] - other.den.get(k, 0)
            if da:
                m = _pw(F.factors[k], da)
                a0, a1 = a0 * m, a1 * m
            if db:
                m = _pw(F.factors[k], db)
                b0, b1 = b0 * m, b1 * m
        return a0, a1, b0, b1, {k: v for k, v in e.items() if v}

    def __add__(self, o):
        if not isinstance(o, Elt):
            if o == 0:
                return self
            o = self.F.const(o)
        if o.is_zero():
            return self
        if self.is_zero():
            return o
        a0, a1, b0, b1, e = self._align(o)
        return Elt(self.F, a0 + b0, a1 + b1, e)

    __radd__ = __add__

    def __neg__(self):
        return Elt(self.F, -self.n0, -self.n1, self.den)

    def __sub__(self, o):
        if not isinstance(o, Elt):
            o = self.F.const(o)
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if not isinstance(o, Elt):
            return Elt(self.F, self.n0 * o, self.n1 * o, self.den)
        if self.is_zero() or o.is_zero():
            return self.F.const(0)
        S = self.F.S
        n0 = self.n0 * o.n0 - S * (self.n1 * o.n1)
        n1 = self.n0 * o.n1 + self.n1 * o.n0
        den = dict(self.den)
        for k, v in o.den.items():
            den[k] = den.get(k, 0) + v
        return Elt(self.F, n0, n1, den)

    __rmul__ = __mul__

    def reduce(self):
        """Cancel registered factors common to the numerator and the denominator."""
        F = self.F
        for k in list(self.den):
            f = F.factors[k]
            while self.den.get(k, 0) > 0:
                q0, r0 = divmod(self.n0, f)
                if r0 != 0:
                    break
                q1, r1 = divmod(self.n1, f)
                if r1 != 0:
                    break
                self.n0, self.n1 = q0, q1
                self.den[k] -= 1
                if self.den[k] == 0:
                    del self.den[k]
        return self

    def conj(self):
        return Elt(self.F, self.n0, -self.n1, self.den)

    def re(self):
        return Elt(self.F, self.n0, self.F.zero_poly, self.den)

    def inv(self):
        """1/x = conj(x) * den / (n0^2 + S n1^2); the norm is factored and registered."""
        F = self.F
        norm = self.n0 * self.n0 + F.S * (self.n1 * self.n1)
        if norm == 0:
            raise ZeroDivisionError("norm zero")
        c, facs = norm.factor()
        newden = {}
        for f, e in facs:
            if f.total_degree() == 0:
                c = c * _pw(f, e)
                continue
            k = F.reg(f)
            newden[k] = newden.get(k, 0) + e
        n0, n1 = self.n0, -self.n1
        # multiply by old den (moving it to numerator)
        for k, v in self.den.items():
            m = _pw(F.factors[k], v)
            n0, n1 = n0 * m, n1 * m
        n0, n1 = n0 / c, n1 / c
        return Elt(F, n0, n1, newden)

    def __truediv__(self, o):
        if not isinstance(o, Elt):
            return Elt(self.F, self.n0 / o, self.n1 / o, self.den)
        return self * o.inv()

    def __rtruediv__(self, o):
        return self.inv() * o

    def __eq__(self, o):
        if isinstance(o, int) and o == 0:
            return self.is_zero()
        return NotImplemented

    def __hash__(self):
        return id(self)


class ExactRing:
    """Adapter so the focus.py algorithm can run on Elt numbers."""

    def __init__(self, F):
        self.F = F
        self.one = F.const(1)
        self.zero = F.const(0)


def focus_exact(A, m, ctx, rows=((0, 1), (0, 1)), verbose=False):
    """A: 3x3 list of fmpq_mpoly (on the Hopf surface D = S*T identically, or the caller
    reduces later).  Returns (F, [g_1..g_m] as Elt (complex), P)."""
    a, b, c = A[0]
    d, e, f = A[1]
    g, h, i = A[2]
    T = a + e + i
    S = a * e + a * i + e * i - b * d - c * g - f * h
    F = Field(ctx, S)
    W = F.W()
    one = F.const(1)
    J = [[F.elt(-A[r][cc]) for cc in range(3)] for r in range(3)]
    Te = F.elt(T)
    lam = [W, -W, -Te]

    def eigvec(mu, rr):
        M = [[J[r][cc] - (mu if r == cc else 0) for cc in range(3)] for r in range(3)]
        u, v = M[rr[0]], M[rr[1]]
        return [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]

    p1 = eigvec(W, rows[0])
    p2 = [t.conj() for t in p1]
    p3 = eigvec(-Te, rows[1])
    P = [[p1[r], p2[r], p3[r]] for r in range(3)]
    # adjugate / det
    def cof(r, cc):
        rs = [x for x in range(3) if x != r]
        cs = [x for x in range(3) if x != cc]
        v = P[rs[0]][cs[0]] * P[rs[1]][cs[1]] - P[rs[0]][cs[1]] * P[rs[1]][cs[0]]
        return v if (r + cc) % 2 == 0 else -v

    C = [[cof(r, cc) for cc in range(3)] for r in range(3)]
    det = P[0][0] * C[0][0] + P[0][1] * C[0][1] + P[0][2] * C[0][2]
    dinv = det.inv()
    Pinv = [[(C[cc][r] * dinv).reduce() for cc in range(3)] for r in range(3)]
    if verbose:
        print("P, Pinv done; factors:", len(F.factors), flush=True)
    Ae = [[F.elt(A[r][cc]) for cc in range(3)] for r in range(3)]

    def polymul_deg(n, P_, Q_):
        out = {}
        for p in range(1, n):
            q = n - p
            if p not in P_ or q not in Q_:
                continue
            for (a1, b1), c1 in P_[p].items():
                for (a2, b2), c2 in Q_[q].items():
                    k = (a1 + a2, b1 + b2)
                    out[k] = out[k] + c1 * c2 if k in out else c1 * c2
        return out

    def acc(dct, key, val):
        dct[key] = dct[key] + val if key in dct else val

    N = 2 * m + 1
    h = [dict() for _ in range(3)]
    gg = [dict(), dict()]
    for n in range(2, N + 1):
        V = []
        for k in range(3):
            gr = {}
            if k == 0:
                gr[1] = {(1, 0): one}
            elif k == 1:
                gr[1] = {(0, 1): one}
            for d_, poly in h[k].items():
                gr[d_] = poly
            V.append(gr)
        U = []
        for r in range(3):
            gr = {}
            for k in range(3):
                for d_, poly in V[k].items():
                    if d_ >= n:
                        continue
                    tgt = gr.setdefault(d_, {})
                    for mon, cf in poly.items():
                        acc(tgt, mon, P[r][k] * cf)
            U.append(gr)
        AU = []
        for r in range(3):
            gr = {}
            for k in range(3):
                for d_, poly in U[k].items():
                    tgt = gr.setdefault(d_, {})
                    for mon, cf in poly.items():
                        acc(tgt, mon, Ae[r][k] * cf)
            AU.append(gr)
        Qn = [polymul_deg(n, U[r], AU[r]) for r in range(3)]
        Qn = [{mon: -cf for mon, cf in q.items()} for q in Qn]
        Fn = []
        for k in range(3):
            out = {}
            for r in range(3):
                for mon, cf in Qn[r].items():
                    acc(out, mon, Pinv[k][r] * cf)
            Fn.append(out)
        for k in range(3):
            for p_, hp in h[k].items():
                q_ = n + 1 - p_
                if q_ < 2:
                    continue
                for j in range(2):
                    gq = gg[j].get(q_)
                    if not gq:
                        continue
                    for (a1, b1), c1 in hp.items():
                        e1 = a1 if j == 0 else b1
                        if e1 == 0:
                            continue
                        dmon = (a1 - 1, b1) if j == 0 else (a1, b1 - 1)
                        for (a2, b2), c2 in gq.items():
                            mon = (dmon[0] + a2, dmon[1] + b2)
                            acc(Fn[k], mon, -(c1 * c2 * e1))
        for k in range(3):
            for mon, R in Fn[k].items():
                a_, b_ = mon
                if k == 0 and a_ == b_ + 1:
                    gg[0].setdefault(n, {})[mon] = R.reduce() if REDUCE else R
                elif k == 1 and b_ == a_ + 1:
                    gg[1].setdefault(n, {})[mon] = R.reduce() if REDUCE else R
                else:
                    div = W * (a_ - b_) - lam[k]
                    h[k].setdefault(n, {})[mon] = (R / div).reduce() if REDUCE else R / div
        if verbose:
            print("degree", n, "done; factors:", len(F.factors), flush=True)
    gs = []
    for kk in range(1, m + 1):
        gs.append(gg[0].get(2 * kk + 1, {}).get((kk + 1, kk)))
    return F, gs, P
