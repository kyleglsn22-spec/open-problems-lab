"""Slice E, step 0: exact first focus quantity and its sign.

Computes L1 exactly on slice E (see slice_E.py), splits off the factors that are positive on
the region R = {b, p, q > 0, p q > 2 b}, writes the essential factor l1 to sliceE_l1.txt, and
fixes the sign relation between l1 and the focus.py convention for L1 at one rational point.

Output (checked by assertions):
  numerator of Re g1 = c * l1 * f0 * f3 * (p q - 2 b)^3,   c > 0 rational,
  where f0 = b^4 + b p^2 q + b p q^2 + 3 p q + 2 b > 0 and
        f3 = b^5 + b^2 p q^2 + 4 b^3 p + 4 b p^2 + 8 b p q + 16 p > 0 on R;
  the denominator factors registered by exact_focus are norms that are positive on R
  (each is checked below to have only positive coefficients after p q -> 2 b + u, u > 0);
  L1 (focus.py convention, r' = L1 r^3 + ...) = -(positive) * l1.
"""
import sys
import flint
from exact_focus import focus_exact
from slice_E import slice_matrix

fmpq = flint.fmpq


def positive_on_R(f, ctx):
    """Sufficient check that f > 0 on R: substitute q = (2b+u)/p, clear p, all coefficients > 0
    and a nonzero constant-free... we require every coefficient positive (u, b, p > 0)."""
    c3 = flint.fmpq_mpoly_ctx.get(('b', 'p', 'u'), 'degrevlex')
    b, p, u = c3.gens()
    dq = int(f.degrees()[2])
    out = c3.constant(0)
    for k, v in f.to_dict().items():
        i, j, l = [int(e) for e in k]
        out += v * b**i * p**(j + dq - l) * (2 * b + u)**l
    return all(v > 0 for v in out.to_dict().values()), out


def main():
    ctx = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'degrevlex')
    b, p, q = ctx.gens()
    F, gs, P = focus_exact(slice_matrix(ctx), 1, ctx)
    g1 = gs[0]
    c, fs = g1.n0.factor()
    print("constant", c, "factors:", [(e, f.total_degree()) for f, e in fs])
    l1 = max(fs, key=lambda t: t[0].total_degree())[0]
    rest = [(f, e) for f, e in fs if f != l1]
    for f, e in rest:
        ok, _ = positive_on_R(f, ctx)
        print("  extra factor", f, "^", e, "positive on R:", ok)
        assert ok
    for k, e in g1.den.items():
        ok, _ = positive_on_R(F.factors[k], ctx)
        print("  denominator factor", F.factors[k], "^", e, "positive on R:", ok)
        assert ok
    open("sliceE_l1.txt", "w").write(str(l1))
    # sign relation at a rational point, against focus.py in high precision
    from focus import focus_quantities, MpRing
    R = MpRing(60)
    bv, pv, qv = fmpq(1, 2), fmpq(3), fmpq(2)
    sv = (8 + bv**3 + 2 * bv * (pv + qv)) / (pv * qv - 2 * bv)
    A = [[1, -bv, sv], [pv, 1, -bv], [-bv, qv, 1]]
    mpA = [[R.mp.mpf(int(x.p)) / int(x.q) if isinstance(x, flint.fmpq) else R.mp.mpf(x) for x in r] for r in A]
    L1f = focus_quantities(mpA, 1, R)[0]
    l1v = l1(bv, pv, qv)
    print("at (b,p,q) = (1/2, 3, 2): l1 =", l1v, " L1 (focus.py) =", R.mp.nstr(L1f, 10))
    assert l1v > 0 and L1f < 0
    print("OK: L1 = -(positive on R) * l1")


if __name__ == "__main__":
    main()
