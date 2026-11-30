"""Exact focus quantities on slice E of the predation loop tri15.

Slice E: all three species equally self-limited (A_ii = 1) and equally efficient at
turning prey into growth (A_12 = A_23 = A_31 = -b); predation pressures p = A_21, q = A_32
are free and s = A_13 is fixed by the Hopf condition D = S*T:
    s (p q - 2 b) = 8 + b^3 + 2 b (p + q).
Equilibrium at (1,1,1), growth rates = row sums.  Region: b, p, q > 0 and p q > 2 b (s > 0).
We use A' = (p q - 2 b) A, a positive time rescaling on the region, so A' is polynomial.
"""
import sys, time, pickle
import flint
from exact_focus import focus_exact

def slice_matrix(ctx):
    b, p, q = ctx.gens()
    dl = p * q - 2 * b
    s_num = 8 + b**3 + 2 * b * (p + q)
    return [[dl, -b * dl, s_num], [p * dl, dl, -b * dl], [-b * dl, q * dl, dl]]

if __name__ == "__main__":
    m = int(sys.argv[1])
    ctx = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'degrevlex')
    A = slice_matrix(ctx)
    t = time.time()
    F, gs, P = focus_exact(A, m, ctx, verbose=True)
    print("time", time.time() - t)
    out = {"factors": [str(f) for f in F.factors], "S": str(F.S),
           "g": [(str(g.n0), str(g.n1), g.den) for g in gs]}
    for k, g in enumerate(gs, 1):
        print("L%d: re terms %d, deg %d; den %s" % (k, len(g.n0), g.n0.total_degree(), g.den))
    pickle.dump(out, open("sliceE_m%d.pkl" % m, "wb"))
    print("factors:", [ (i, f.total_degree(), len(f)) for i, f in enumerate(F.factors)])
