"""Claim LV4-C2: symmetric rings of species have at most 1 small limit cycle.

General theorem (hand proof in ledger/lv4-cycle-caps.md): for an n-species ring with rotation symmetry
(circulant A, A[i][j] = c[(j-i) mod n]), with lambda_m = sum_j c_j zeta^(j m), at a Hopf point in Fourier mode k
(lambda_k = -i w, w > 0) Kuznetsov's quantity is
    Re c = -2 w^2 Re(lambda_2k) / |lambda_2k + 2 i w|^2,
so sign(L1) = -sign(Re lambda_2k); and when 3k = 0 (mod n) the point is a centre.

Part 1 below is an independent exact computation for n = 4.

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
import sys, os, random, math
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

def general(seed=5):
    """n = 5..8: sign(L1) from focusn.py equals -sign(Re lambda_2k); n = 6, k = 2 (3k = 0 mod n): L1..L3 = 0 at 300 bits."""
    import numpy as np, cmath, flint
    from flint import acb
    from focusn import focus_quantities, ComplexRing, AcbRing
    rng = random.Random(seed)
    ok = True
    for n in (5, 6, 7, 8):
        bad = tot = 0
        while tot < 150:
            c = [1.0] + [rng.uniform(-3, 3) for _ in range(n - 1)]
            k = rng.randint(1, (n - 1) // 2)
            if (3 * k) % n == 0:
                continue
            js = [j for j in range(1, n) if abs(math.cos(2 * math.pi * j * k / n)) > 0.3]
            j0 = rng.choice(js)
            lam = lambda m: sum(c[j] * cmath.exp(2j * math.pi * j * m / n) for j in range(n))
            c[j0] -= lam(k).real / math.cos(2 * math.pi * j0 * k / n)
            w = abs(lam(k).imag)
            if w < 0.05 or min(abs(lam(m).real) for m in range(n) if m not in (k, n - k)) < 1e-3:
                continue
            A = [[c[(j - i) % n] for j in range(n)] for i in range(n)]
            L1 = focus_quantities(A, 1, ComplexRing, omega2=w * w)[0].real
            tot += 1
            bad += (L1 > 0) != (lam(2 * k).real < 0)
        print(f'n = {n}: sign(L1) = -sign(Re lambda_2k) at {tot - bad}/{tot} random Hopf points')
        ok &= bad == 0
    # centre case n = 6, k = 2, exact-ish: Hopf condition linear in c_1 for mode 2 (cos(2 pi 2/6) = -1/2)
    flint.ctx.prec = 300
    R = AcbRing(300)
    from flint import arb
    worst = 0
    for t in range(5):
        c = [arb(1)] + [arb(rng.uniform(-3, 3)) for _ in range(5)]
        # Re lambda_2 = c0 - (c1 + c2 + c4 + c5)/2 + c3 = 0  ->  solve for c1
        c[1] = 2 * (c[0] + c[3]) - c[2] - c[4] - c[5]
        w2 = (arb(3) / 4) * (c[1] - c[2] + c[4] - c[5]) ** 2
        A = [[acb(c[(j - i) % 6]) for j in range(6)] for i in range(6)]
        L = focus_quantities(A, 3, R, omega2=acb(w2))
        worst = max(worst, max(abs(float(x.real.mid())) for x in L))
    print(f'n = 6, mode k = 2 (centre case): max |L1..L3| over 5 random rings = {worst:.1e} (300 bits)')
    ok &= worst < 1e-60
    return ok

if __name__ == '__main__':
    ok = exact() & numeric() & general()
    print('ALL OK' if ok else 'FAIL')
