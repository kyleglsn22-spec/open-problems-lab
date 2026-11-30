"""Exact first Lyapunov coefficient (up to a positive factor) for n-species Lotka-Volterra at the
equilibrium (1,..,1), u' = -A u - u*(A u), by Kuznetsov's formula (Elements of Applied Bifurcation
Theory, 3rd ed., eq. (3.20); no cubic terms here):

    c = <p, -2 B(q, J^-1 B(q, qbar)) + B(qbar, (2 i w - J)^-1 B(q, q))>,   J q = i w q, J^T p = -i w p, <p,q> = 1,
    L1 = Re(c) / (2 w),

so sign(L1) = sign(Re c), whichever of the two conjugate eigenvalues is used for i w.
Arithmetic is exact in K = Q(params)(W), W^2 = -S (exact_focus.Field from ../lv3-limit-cycles).
The caller supplies A (entries: Elt) on the Hopf set and i w as an Elt."""
import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lv3-limit-cycles'))
from exact_focus import Field, Elt

def det(M):
    n = len(M)
    if n == 1: return M[0][0]
    if n == 2: return M[0][0]*M[1][1] - M[0][1]*M[1][0]
    tot = None
    for c in range(n):
        if M[0][c].is_zero(): continue
        minor = [row[:c]+row[c+1:] for row in M[1:]]
        t = M[0][c]*det(minor)
        if c % 2: t = -t
        tot = t if tot is None else tot + t
    return tot if tot is not None else M[0][0]*0

def nullvec(M):
    n = len(M)
    for r in range(n):
        v = []
        for c in range(n):
            minor = [row[:c]+row[c+1:] for k, row in enumerate(M) if k != r]
            d = det(minor); v.append(d if (r+c) % 2 == 0 else -d)
        v = [x.reduce() for x in v]
        if any(not x.is_zero() for x in v):
            return v
    raise ValueError('no null vector')

def solve(M, b):
    """Cramer's rule (n small)."""
    n = len(M)
    D = det(M); Di = D.inv()
    out = []
    for c in range(n):
        Mc = [row[:c] + [b[r]] + row[c+1:] for r, row in enumerate(M)]
        out.append((det(Mc)*Di).reduce())
    return out

def L1_numer(F, A, iw):
    """Returns Re(c) where c = <p, -2B(q, J^-1 B(q,qb)) + B(qb, (2iw-J)^-1 B(q,q))>, <p,q>=1.
    L1 (Kuznetsov) = Re(c)/(2 omega): same sign."""
    n = len(A)
    zero = F.const(0)
    J = [[-A[r][c] for c in range(n)] for r in range(n)]
    q = nullvec([[J[r][c] - (iw if r == c else zero) for c in range(n)] for r in range(n)])
    pb = nullvec([[J[c][r] - (iw if r == c else zero) for c in range(n)] for r in range(n)])  # pbar: J^T pbar = iw pbar
    s = sum((pb[i]*q[i] for i in range(1, n)), pb[0]*q[0]).reduce()
    si = s.inv()
    pb = [(x*si).reduce() for x in pb]
    qb = [x.conj() for x in q]
    def Bf(x, y):
        Ax = [sum((A[i][j]*x[j] for j in range(1, n)), A[i][0]*x[0]) for i in range(n)]
        Ay = [sum((A[i][j]*y[j] for j in range(1, n)), A[i][0]*y[0]) for i in range(n)]
        return [(-(x[i]*Ay[i] + y[i]*Ax[i])).reduce() for i in range(n)]
    a = solve(J, Bf(q, qb))
    M2 = [[(iw*2 if r == c else zero) - J[r][c] for c in range(n)] for r in range(n)]
    b = solve(M2, Bf(q, q))
    t1 = Bf(q, a); t2 = Bf(qb, b)
    val = sum(((pb[i]*(t1[i]*(-2) + t2[i])) for i in range(1, n)), pb[0]*(t1[0]*(-2) + t2[0]))
    return val.re().reduce()
