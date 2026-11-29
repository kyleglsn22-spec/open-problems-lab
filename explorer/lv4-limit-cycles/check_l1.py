"""Independent check of L1 for n = 4: Kuznetsov's first-Lyapunov-coefficient formula
(Elements of Applied Bifurcation Theory, eq. 3.20) on random coupled 4-species Hopf points.
With q = our eigenvector p1 and <p, q> = 1, Re c1 must equal our L1 (time scaled so omega = 1)."""
import numpy as np, random
from focusn import focus_quantities, ComplexRing, hopf4

def rand_hopf(rng):
    while True:
        A = np.array([[rng.uniform(-2, 2) for _ in range(4)] for _ in range(4)])
        for i in range(4): A[i, i] = rng.uniform(0.2, 2)
        # solve H = 0 for A[0][1] by bisection/secant over a polynomial (H is polynomial in it)
        xs = np.linspace(-5, 5, 9); vals = []
        for x in xs:
            B = A.copy(); B[0, 1] = x; vals.append(hopf4(B.tolist())[0])
        co = np.polyfit(xs, vals, 8)
        for r in np.roots(co):
            if abs(r.imag) < 1e-9:
                B = A.copy(); B[0, 1] = r.real
                H, w2, c = hopf4(B.tolist())
                if w2 > 0 and abs(H) < 1e-8 and abs(c[0]) > 0.1 and abs(c[3]) > 0.1:
                    return B

def kuz(A):
    n = 4
    H, w2, _ = hopf4(A.tolist()); w = np.sqrt(w2)
    As = A / w; J = -As
    ev, V = np.linalg.eig(J)
    i0 = np.argmin(abs(ev - 1j))
    # use our eigenvector normalization: recompute via focusn's adjugate choice
    return J

def Bform(x, y, As):
    # u' = -u (A u) componentwise, quadratic part: Q(u) = -u * (As u); B(x,y) = -(x*(As y) + y*(As x))
    return -(x * (As @ y) + y * (As @ x))

rng = random.Random(1)
for t in range(5):
    A = rand_hopf(rng)
    L1 = focus_quantities(A.tolist(), 1, ComplexRing)[0]
    # rebuild q exactly as focusn does
    H, w2, _ = hopf4(A.tolist()); w = np.sqrt(w2); As = A / w; J = -As
    M = J - 1j * np.eye(4)
    best = None
    for r in range(4):
        vec = []
        for c in range(4):
            minor = np.delete(np.delete(M, r, 0), c, 1)
            d = np.linalg.det(minor); vec.append(d if (r + c) % 2 == 0 else -d)
        vec = np.array(vec); nrm = np.sum(abs(vec))
        if best is None or nrm > best[0]: best = (nrm, vec)
    q = best[1]
    ev, W = np.linalg.eig(J.T)
    p = W[:, np.argmin(abs(ev + 1j))]       # J^T p = -i p  (so p^H J = i p^H)
    p = p / np.conj(np.vdot(p, q))          # <p,q> = p^H q = 1
    a = Bform(q, q, As); b = Bform(q, np.conj(q), As)
    c1 = 0.5 * np.vdot(p, -2 * Bform(q, np.linalg.solve(J, b), As)
                       + Bform(np.conj(q), np.linalg.solve(2j * np.eye(4) - J, a), As))
    print(f'L1 focusn = {L1:+.10e}   Kuznetsov Re c1 = {c1.real:+.10e}   rel diff {abs(L1-c1.real)/abs(L1):.1e}')
