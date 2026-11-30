"""Slice P, step 0: exact first focus quantity on slice P and its sign.

A = [[1,-u,c],[c,1,-v],[-w,c,1]], w from Hopf: w (uv + 2c) = c^3 - 2c(u+v) - 8.
We use A' = (uv + 2c) A (positive time change).  Region RP: u, v, c > 0, c^3 > 8 + 2c(u+v)
(so c > 2).  Writes dp_l1.txt (variables ordered c, v, u) and checks:
  * every extra factor of the numerator and every denominator factor is positive on RP,
  * L1 (focus.py convention) = -(positive) * l1P.
"""
import flint
from exact_focus import focus_exact

fmpq = flint.fmpq


def pos_on_RP(f, c):
    """All coefficients positive, or all positive after removing c^4 - 2c (which is > 0 as c^3 > 8)."""
    if all(x > 0 for x in f.to_dict().values()):
        return True
    g = f - c**4 + 2 * c
    return f != g and all(x > 0 for x in g.to_dict().values())


def main():
    ctx = flint.fmpq_mpoly_ctx.get(('u', 'v', 'c'), 'degrevlex')
    u, v, c = ctx.gens()
    dl = u * v + 2 * c
    wn = c**3 - 2 * c * (u + v) - 8
    A = [[dl, -u * dl, c * dl], [c * dl, dl, -v * dl], [-wn, c * dl, dl]]
    F, gs, P = focus_exact(A, 1, ctx)
    g1 = gs[0]
    cst, fs = g1.n0.factor()
    l1 = max(fs, key=lambda t: t[0].total_degree())[0]
    print("constant", cst, "factors", [(e, f.total_degree()) for f, e in fs])
    for f, e in fs:
        if f != l1:
            assert pos_on_RP(f, c), f
            print("  extra factor positive on RP:", f, "^", e)
    for k, e in g1.den.items():
        assert pos_on_RP(F.factors[k], c), F.factors[k]
        print("  denominator factor positive on RP:", F.factors[k], "^", e)
    c3 = flint.fmpq_mpoly_ctx.get(('c', 'v', 'u'), 'lex')
    h = c3.from_dict({(int(k[2]), int(k[1]), int(k[0])): val for k, val in l1.to_dict().items()})
    open("dp_l1.txt", "w").write(str(h))
    from focus import focus_quantities, MpRing
    R = MpRing(60)
    uv, vv, cv = fmpq(1, 2), fmpq(1), fmpq(4)
    wv = (cv**3 - 2 * cv * (uv + vv) - 8) / (uv * vv + 2 * cv)
    assert wv > 0
    m = lambda x: R.mp.mpf(int(x.p)) / int(x.q)
    Am = [[R.mp.mpf(1), -m(uv), m(cv)], [m(cv), R.mp.mpf(1), -m(vv)], [-m(wv), m(cv), R.mp.mpf(1)]]
    L1f = focus_quantities(Am, 1, R)[0]
    lv = l1(uv, vv, cv)
    print("at (u,v,c) = (1/2,1,4): l1P =", lv, " L1 (focus.py) =", R.mp.nstr(L1f, 10))
    assert lv > 0 and L1f < 0
    print("OK: L1 = -(positive on RP) * l1P")


if __name__ == "__main__":
    main()
