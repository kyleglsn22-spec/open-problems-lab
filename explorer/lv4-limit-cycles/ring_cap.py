"""Claim LV4-C2: symmetric 4-species rings have at most 1 small limit cycle.

A web of 4 species in a ring with rotation symmetry (species i+1 is to i+2 what i is to i+1) has a
circulant interaction matrix. After moving the symmetric equilibrium to (1,1,1,1) and rescaling time
(self-limitation A_ii = 1):
    A[i][i] = 1, A[i][i+1] = a (effect of the next species), A[i][i-1] = b (previous), A[i][i+2] = g (opposite).
Eigenvalues of J = -A: -(1 + a + b + g), -(1 - a - b + g), and -(1 - g) -+ i (a - b).
So the Hopf points are exactly g = 1, a != b, with the other eigenvalues -(2 + a + b), -(2 - a - b).

This script computes Re c (Kuznetsov; sign(L1) = sign(Re c)) exactly in Q(a, b) and checks the factorisation
    Re c = 2 (a + b - 2) ((a-1)^2 + (b-1)^2) ((a+1)^2 + (b+1)^2) (a - b)^4 / ((a + b - 2)^2 + 4 (a - b)^2),
then compares the sign with focusn.py (normal-form code, independent algorithm) at 400 random Hopf points.
Runtime: a few seconds.
"""
import sys, os, random
import flint
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from exact_l1n import Field, L1_numer

def exact():
    ctx = flint.fmpq_mpoly_ctx.get(('a', 'b'), 'degrevlex')
    a, b = ctx.gens()
    F = Field(ctx, ctx.constant(1))            # W = i
    one = ctx.constant(1)
    A = [[None] * 4 for _ in range(4)]
    for i in range(4):
        A[i][i] = F.elt(one); A[i][(i + 1) % 4] = F.elt(a)
        A[i][(i - 1) % 4] = F.elt(b); A[i][(i + 2) % 4] = F.elt(one)
    # J = -A has eigenvector q_k = (zeta^{jk}), zeta = i, eigenvalue -(1 + a i - 1 - b i) = i (b - a)
    v = L1_numer(F, A, F.W() * F.elt(b - a))
    num = v.n0
    den = one
    for k, e in v.den.items():
        den = den * F.factors[k] ** e
    claimed_num = 2 * (a + b - 2) * ((a - 1)**2 + (b - 1)**2) * ((a + 1)**2 + (b + 1)**2) * (a - b)**4
    claimed_den = (a + b - 2)**2 + 4 * (a - b)**2
    ok = num * claimed_den == claimed_num * den
    print('exact Re c numerator  :', num.factor())
    print('exact Re c denominator:', den.factor())
    print('matches the claimed factorisation:', ok)
    return ok

def numeric(n=400, seed=1):
    import numpy as np
    from focusn import focus_quantities, ComplexRing, hopf4
    rng = random.Random(seed)
    bad = 0
    for _ in range(n):
        a, b = rng.uniform(-5, 5), rng.uniform(-5, 5)
        A = np.eye(4)
        for i in range(4):
            A[i][(i + 1) % 4] = a; A[i][(i - 1) % 4] = b; A[i][(i + 2) % 4] = 1.0
        H, w2, c = hopf4(A.tolist())
        L1 = focus_quantities(A.tolist(), 1, ComplexRing, omega2=w2)[0].real
        f = (a + b - 2) * ((a - 1)**2 + (b - 1)**2) * ((a + 1)**2 + (b + 1)**2) * (a - b)**4
        bad += (L1 > 0) != (f > 0)
    print(f'focusn.py L1 sign agrees with the formula at {n - bad}/{n} random Hopf points')
    return bad == 0

if __name__ == '__main__':
    ok = exact() & numeric()
    print('ALL OK' if ok else 'FAIL')
