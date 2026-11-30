"""Slice P, step 2: l1P vanishes on RP only on the symmetric line u = v = w (= c - 2).

Uses l1P(c,v,u) = -l1E(-c,-v,-u) (checked in sliceP_cad.py), so a zero of l1P in RP is a zero of
l1E at (b,p,q) = (-c,-v,-u).  By step 1 l1P >= 0 on RP, so zeros are local minima and all
partial derivatives vanish.  As in sliceE_zeros.py, (b,p) then lies on the line p = 2 + b or on
D48 = R54 = R55 = 0.
(a) Line p = 2 + b, i.e. v = c - 2 (c > 2): l1E = (q-2-b)^2 M(b,q).  The double root q = 2 + b is
    u = c - 2, the symmetric web (u = v = w = c - 2, a centre).  We check M(-c,-u) has no root
    with 0 < u < U(c, c-2) for c > 2 by a one-level decomposition in c (exact).
(b) Off the line: b = -c is a NEGATIVE real root of gcd(Res_p(D48,R54), Res_p(D48,R55)); for each,
    take negative real roots p* = -v* of D48(b*,.), and check (200 digits) that no real root
    q* of l1E(b*,p*,.) gives u = -q* in (0, U(c,v)).
"""
import sys, time
import flint
import mpmath as mp
from polyio import parse
from sliceE_cad import uni, real_roots, samples_from_roots

mp.mp.dps = 200
fmpq = flint.fmpq


def main():
    t0 = time.time()
    ctx = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'lex')
    c2 = flint.fmpq_mpoly_ctx.get(('b', 'p'), 'lex')
    c1 = flint.fmpq_mpoly_ctx.get(('z',), 'lex')
    cc = flint.fmpq_mpoly_ctx.get(('c', 'u'), 'lex')
    B, P = c2.gens()
    Z = c1.gen(0)
    b, p, q = ctx.gens()
    l1 = parse(open('sliceE_l1.txt').read(), ctx)
    # (a)
    on_line = l1.compose(b, 2 + b, q)
    cst, fs = on_line.factor()
    M = [f for f, e in fs if f != (b - q + 2) and f != -(b - q + 2)][0]
    C, U_ = cc.gens()
    N = M.compose(-C, cc.constant(0), -U_, ctx=cc) if False else None
    Md = M.to_dict()
    N = sum((cc.from_dict({(int(k[0]), int(k[2])): v * (-1) ** (int(k[0]) + int(k[2]))}) for k, v in Md.items()), cc.constant(0))
    # U(c, c-2) = (c-2)(c^2+4)/(2c); clear: fibre u in (0, Uc)
    du = int(N.degrees()[1])
    walls = [f for f, e in N.discriminant('u').factor()[1]]
    walls += [f for f, e in N.compose(C, cc.constant(0)).factor()[1]]
    num = (C - 2) * (C**2 + 4)
    NU = sum((cc.from_dict({(int(k[0]), 0): v}) * num**int(k[1]) * (2 * C)**(du - int(k[1])) for k, v in N.to_dict().items()), cc.constant(0))
    walls += [f for f, e in NU.factor()[1]]
    walls += [f for f, e in sum((cc.from_dict({(int(k[0]), 0): v}) for k, v in N.to_dict().items() if int(k[1]) == du), cc.constant(0)).factor()[1]]
    croots = []
    for w in walls:
        if w.total_degree() == 0:
            continue
        up = uni(w.compose(Z, c1.constant(0), ctx=c1))
        croots += [x for x in real_roots(up) if x.upper() > 2]
    croots.append(flint.arb(2))
    croots.sort(key=lambda a: float(a.mid()))
    cs = [x for x in samples_from_roots(croots, left=fmpq(0)) if x > 2]
    for c0 in cs:
        fu = uni(N.compose(c1.constant(c0), Z, ctx=c1))
        Uc = (c0 - 2) * (c0**2 + 4) / (2 * c0)
        rs = [x for x in real_roots(fu) if x.upper() > 0 and x.lower() < Uc]
        assert not rs, ("line root", c0)
    print("(a) on the symmetric line v = c - 2: M(-c,-u) has no root with 0 < u < U, %d c-cells: ok" % len(cs))
    # (b)
    two = lambda f: f.compose(B, P, c2.constant(0), ctx=c2)
    big = lambda f: max(f.factor()[1], key=lambda t: t[0].total_degree())[0]
    D = big(two(l1.discriminant('q')))
    R54 = big(two(l1.resultant(l1.derivative('p'), 'q')))
    R55 = big(two(l1.resultant(l1.derivative('b'), 'q')))
    # the factors dropped by big() must be exactly these (audit request)
    allowed = {str(f) for f in (B, P, B - 2, B - P + 2, B**2 + 2 * P, B * P + 4)}
    for full, kept in ((l1.discriminant('q'), D), (l1.resultant(l1.derivative('p'), 'q'), R54),
                       (l1.resultant(l1.derivative('b'), 'q'), R55)):
        for f, e in two(full).factor()[1]:
            if f != kept and f != -kept:
                assert str(f) in allowed or str(-f) in allowed, ("unexpected dropped factor", f)
    U = lambda f: uni(f.compose(Z, c1.constant(0), ctx=c1))
    g = U(D.resultant(R54, 'p')).gcd(U(D.resultant(R55, 'p')))
    bstars = [x for x in real_roots(g) if x.lower() < 0]
    for x in bstars:
        assert x.upper() < 0
    print("negative candidate b values:", [x.mid().str(12, radius=False) for x in bstars], " %.0fs" % (time.time() - t0))
    Q = lambda v: mp.mpf(int(v.p)) / int(v.q)
    bad = 0
    for bx in bstars:
        bs = mp.mpf(bx.mid().str(180, radius=False))
        cp = {}
        for k, v in D.to_dict().items():
            cp[int(k[1])] = cp.get(int(k[1]), 0) + Q(v) * bs ** int(k[0])
        try:
            proots = mp.polyroots([cp.get(i, 0) for i in range(max(cp), -1, -1)], maxsteps=500, extraprec=1500)
        except mp.libmp.libhyper.NoConvergence:
            bq = fmpq(int(round(float(bs) * 10**6)), 10**6)
            assert abs(Q(bq) - bs) < mp.mpf(10) ** -150
            proots = []
            for f, e in uni(D.compose(c1.constant(bq), Z, ctx=c1)).factor()[1]:
                proots += mp.polyroots([Q(x) for x in f.coeffs()[::-1]], maxsteps=500, extraprec=800)
        cval = -bs
        for pr in proots:
            if abs(mp.im(pr)) > mp.mpf(10) ** -40 or mp.re(pr) >= 0:
                continue
            vval = -mp.re(pr)
            Uval = (cval**3 - 8 - 2 * cval * vval) / (2 * cval)
            cq = {}
            for k, v in l1.to_dict().items():
                cq[int(k[2])] = cq.get(int(k[2]), 0) + Q(v) * bs ** int(k[0]) * mp.re(pr) ** int(k[1])
            qr = mp.polyroots([cq.get(i, 0) for i in range(max(cq), -1, -1)], maxsteps=500, extraprec=1500)
            us = [-mp.re(z) for z in qr if abs(mp.im(z)) < mp.mpf(10) ** -40]
            inside = [x for x in us if 0 < x < Uval]
            print("  c*=%s v*=%s U=%s real u-roots %s" % (mp.nstr(cval, 8), mp.nstr(vval, 8), mp.nstr(Uval, 6), [mp.nstr(x, 6) for x in us]))
            bad += len(inside)
    print("roots inside RP at candidate points:", bad)
    assert bad == 0
    print("RESULT: in RP, l1P = 0 only on the symmetric line.  (%.0fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
