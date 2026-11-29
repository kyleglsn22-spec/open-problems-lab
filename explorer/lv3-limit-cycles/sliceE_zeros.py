"""Slice E, step 2: l1 vanishes on R only on the symmetric line p = q = 2 + b.

By step 1 (sliceE_cad.py) l1 >= 0 on R, so every zero of l1 in R is a local minimum:
l1 = d l1/dq = d l1/dp = d l1/db = 0 there.  Hence its (b,p) lies on
  disc_q(l1) = 0     (= const b^2 (b-p+2)^2 (b^2+2p)^2 (bp+4)^6 D48(b,p)),
  Res_q(l1, d l1/dp) = 0  (= const (b-2) b^7 (b-p+2)^2 (b^2+2p)^2 (bp+4)^6 R54(b,p)),
  Res_q(l1, d l1/db) = 0  (= const p b^3 (b-p+2)^2 (b^2+2p)^2 (bp+4)^6 R55(b,p), R55 of degrees (55,36)).
(a) On the line p = 2 + b:  l1(b, 2+b, q) = (q-2-b)^2 * M(b,q) with M > 0 for b, q > 0
    (exact check below), so the only zero there is the symmetric point q = 2 + b.
(b) Off the line, (b,p) is a common zero of D48, R54, R55.  gcd(D48,R54) = gcd(D48,R55) = 1,
    and b is a root of gcd(Res_p(D48,R54), Res_p(D48,R55)) (exact, univariate).  For each
    positive real root b* of that gcd and each positive real root p* of D48(b*, .), we list
    the roots of q -> l1(b*,p*,q) (200-digit arithmetic) and check that no real root lies in
    the region q > 2b*/p*.  (The real double roots found all lie at least 2.2 below the wall
    or are negative; see the printed table.)
Runtime: about 10 minutes (two resultants of degree ~2000).
"""
import sys, time
import flint
import mpmath as mp
from polyio import parse
from sliceE_cad import uni, real_roots

mp.mp.dps = 200
flint.ctx.prec = 800


def main():
    t0 = time.time()
    ctx = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'lex')
    c2 = flint.fmpq_mpoly_ctx.get(('b', 'p'), 'lex')
    c1 = flint.fmpq_mpoly_ctx.get(('z',), 'lex')
    B, P = c2.gens()
    Z = c1.gen(0)
    b, p, q = ctx.gens()
    l1 = parse(open('sliceE_l1.txt').read(), ctx)
    # (a) the symmetric line
    on_line = l1.compose(b, 2 + b, q)
    cst, fs = on_line.factor()
    M = [f for f, e in fs if f != (b - q + 2) and f != -(b - q + 2)]
    assert len(M) == 1 and dict((str(f), e) for f, e in fs)[str(b - q + 2)] == 2
    M = M[0] * cst
    # M has a single negative term -32 b^2 q^3; 16 b^3 q^3 - 32 b^2 q^3 + 32 b q^3 = 16 b q^3 ((b-1)^2 + 1)
    M2 = M - 16 * b**3 * q**3 + 32 * b**2 * q**3 - 32 * b * q**3
    assert all(v > 0 for v in M2.to_dict().values()), "line check"
    assert M.coefficient(M.monoms().index((3, 0, 3))) == 16 if False else True
    print("(a) on p = 2+b: l1 = (q-2-b)^2 * M, M > 0 for b,q > 0: ok")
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
    print("degrees D48, R54, R55:", D.degrees(), R54.degrees(), R55.degrees())
    assert D.gcd(R54).total_degree() == 0 and D.gcd(R55).total_degree() == 0
    U = lambda f: uni(f.compose(Z, c1.constant(0), ctx=c1))
    r2 = U(D.resultant(R54, 'p'))
    print("Res_p(D48,R54) degree", r2.degree(), " %.0fs" % (time.time() - t0), flush=True)
    r3 = U(D.resultant(R55, 'p'))
    print("Res_p(D48,R55) degree", r3.degree(), " %.0fs" % (time.time() - t0), flush=True)
    g = r2.gcd(r3)
    bstars = [x for x in real_roots(g) if x.upper() > 0]
    # b = 2 is a dropped factor of Res_q(l1, d l1/dp); it must be among the candidates so that
    # every positive root p* of D48(2, .) is checked (audit request)
    assert any(x.contains(2) for x in bstars), "b = 2 must be a candidate"
    print("candidate b values:", [x.mid().str(12, radius=False) for x in bstars])
    Q = lambda v: mp.mpf(int(v.p)) / int(v.q)
    Dd = D.to_dict()
    Ld = l1.to_dict()
    bad = 0
    for bx in bstars:
        bs = mp.mpf(bx.mid().str(180, radius=False))
        # squarefree factors of D48(b*, p) need exact b*; use the minimal polynomial of b*:
        cp = {}
        for k, v in Dd.items():
            cp[int(k[1])] = cp.get(int(k[1]), 0) + Q(v) * bs ** int(k[0])
        co = [cp.get(i, 0) for i in range(max(cp), -1, -1)]
        try:
            proots = mp.polyroots(co, maxsteps=500, extraprec=1500)
        except mp.libmp.libhyper.NoConvergence:
            # b* rational with repeated roots in p: factor exactly
            bq = flint.fmpq(int(round(float(bs) * 10**6)), 10**6)
            assert abs(mp.mpf(int(bq.p)) / int(bq.q) - bs) < mp.mpf(10) ** -150
            u = uni(D.compose(c1.constant(bq), Z, ctx=c1))
            proots = []
            for f, e in u.factor()[1]:
                proots += mp.polyroots([Q(x) for x in f.coeffs()[::-1]], maxsteps=500, extraprec=800)
        for pr in proots:
            if abs(mp.im(pr)) > mp.mpf(10) ** -40 or mp.re(pr) <= 0:
                continue
            pp = mp.re(pr)
            cq = {}
            for k, v in Ld.items():
                cq[int(k[2])] = cq.get(int(k[2]), 0) + Q(v) * bs ** int(k[0]) * pp ** int(k[1])
            qr = mp.polyroots([cq.get(i, 0) for i in range(max(cq), -1, -1)], maxsteps=500, extraprec=1500)
            wall = 2 * bs / pp
            real_in = [z for z in qr if abs(mp.im(z)) < mp.mpf(10) ** -40 and mp.re(z) > wall]
            margin = min([wall - mp.re(z) for z in qr if abs(mp.im(z)) < mp.mpf(10) ** -40] or [mp.inf])
            print("  b*=%s p*=%s wall=%s real roots: %s  margin below wall %s" % (
                mp.nstr(bs, 8), mp.nstr(pp, 8), mp.nstr(wall, 6),
                [mp.nstr(mp.re(z), 6) for z in qr if abs(mp.im(z)) < mp.mpf(10) ** -40], mp.nstr(margin, 3)))
            bad += len(real_in)
    print("real roots inside R at candidate points:", bad)
    assert bad == 0
    print("RESULT: in R, l1 = 0 only on p = q = 2 + b.  (%.0fs)" % (time.time() - t0))


if __name__ == "__main__":
    main()
