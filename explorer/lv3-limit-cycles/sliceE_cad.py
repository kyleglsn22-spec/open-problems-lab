"""Step 1 of the slice-E proof: the first focus quantity never changes sign.

Let l1(b,p,q) be the essential factor of L1 on slice E (degree 11; see sliceE_l1.txt).
Region R = {b > 0, p > 0, q > 0, p q > 2 b}.  For fixed (b,p) in the open quadrant, let
N(b,p) = number of distinct real roots of q -> l1(b,p,q) in the interval (2b/p, oo).

N(b,p) is constant on every connected set of the quadrant that avoids
  * the zeros of disc_q(l1)    = const * b^2 (b-p+2)^2 (b^2+2p)^2 (bp+4)^6 * D48(b,p),
  * the zeros of lc_q(l1)      = const * p b (4b^2p^2 + b p^3 + 8b^2p - 10bp^2 + 16b^2 - 4bp + 4p^2) q-free part,
  * the zeros of l1(b,p,2b/p)  = const * p b^2 (b^2+2p)^2 (bp+4)^3 * E3(b,p).
E3 and the quartic Q4 have no zeros in the quadrant (checked exactly in check_aux()).  So the
only walls are D48 = 0 and the line p = 2 + b.  We build a cylindrical decomposition of the
quadrant for {D48, p-2-b} (Collins projection: discriminant and leading coefficient of D48 in p,
its resultant with the line, and D48(b,0) for the wall p = 0), pick one rational sample point in
every open 2-cell, and count N there exactly.  If N = 0 at every sample, then N = 0 on a dense
open subset of the quadrant, which forces l1 >= 0 on R (a sign change of the irreducible l1
would create an open set of (b,p) with N >= 1).

All root isolation is certified (FLINT arb/acb root isolation on integer polynomials);
sample points are rationals strictly between certified enclosures.
"""
import sys, pickle, time
import flint
from polyio import parse

fmpq, fmpz_poly, fmpq_poly = flint.fmpq, flint.fmpz_poly, flint.fmpq_poly
flint.ctx.prec = 256


def uni(f):
    """fmpq_mpoly in a 1-variable context -> fmpq_poly."""
    d = {int(k[0]): v for k, v in f.to_dict().items()}
    if not d:
        return fmpq_poly([0])
    return fmpq_poly([d.get(i, 0) for i in range(max(d) + 1)])


def real_roots(up):
    """Return sorted list of arb enclosures of distinct real roots (certified isolation)."""
    if up.degree() <= 0:
        return []
    c, fac = up.factor()
    res = []
    for g, e in fac:
        d = g.denom()
        zp = fmpz_poly([int((x * d).p) for x in g.coeffs()])
        for r, m in zp.complex_roots():
            if r.imag == 0:
                res.append(r.real)
    res.sort(key=lambda a: float(a.mid()))
    for a, b in zip(res, res[1:]):
        assert a.upper() < b.lower(), "enclosures overlap; raise precision"
    return res


def arb_to_q_upper(a):
    m, e = a.upper().mid().man_exp()
    return fmpq(int(m)) * (fmpq(2) ** int(e) if e >= 0 else fmpq(1, 2 ** (-int(e))))


def arb_to_q_lower(a):
    m, e = a.lower().mid().man_exp()
    return fmpq(int(m)) * (fmpq(2) ** int(e) if e >= 0 else fmpq(1, 2 ** (-int(e))))


def simple_between(lo, hi):
    """A rational with small height strictly between lo < hi."""
    assert lo < hi
    # try dyadics with growing denominators
    k = 0
    while True:
        den = 2 ** k
        import math
        n = int(math.floor(float(lo * den))) + 1
        x = fmpq(n, den)
        while x <= lo:
            n += 1
            x = fmpq(n, den)
        if x < hi:
            return x
        k += 1


def samples_from_roots(roots, left=fmpq(0), right_extra=True):
    """Rational sample points in each open interval cut out by the roots (> left)."""
    rts = [r for r in roots if r.upper() > left]
    for r in rts:
        assert r.lower() > left, "root enclosure touches the left wall"
    pts = []
    prev = left
    for r in rts:
        pts.append(simple_between(prev, arb_to_q_lower(r)))
        prev = arb_to_q_upper(r)
    pts.append(simple_between(prev, prev + 1) if right_extra else None)
    return pts


def count_q_roots(l1, b0, p0, ctx3, c1):
    """Distinct real roots of l1(b0,p0,q) in (2 b0/p0, oo), exact."""
    Q = c1.gen(0)
    f = l1.compose(c1.constant(b0), c1.constant(p0), Q, ctx=c1)
    up = uni(f)
    lo = 2 * b0 / p0
    n = 0
    for r in real_roots(up):
        if r.lower() > lo:
            n += 1
        elif r.upper() <= lo:
            pass
        else:
            # enclosure contains the wall: check whether lo itself is a root
            if up(lo) == 0:
                raise RuntimeError("root exactly on wall")
            raise RuntimeError("ambiguous root near wall; raise precision")
    return n


def check_aux():
    """E3 > 0 and Q4 > 0 on the open quadrant b, p > 0 (exact)."""
    # E3 = (2p+1) b^2 + (2p^2-5p) b + (2p^3 - p^2 + 2p); disc_b = -p (12p^3+20p^2-13p+8).
    cub = fmpq_poly([8, -13, 20, 12])
    assert all(r.upper() <= 0 for r in real_roots(cub)) and cub(0) > 0, "cubic"
    # leading coeff 2p+1 > 0 and disc < 0  =>  E3 > 0.
    # Q4 = (4p^2+8p+16) b^2 + p(p^2-10p-4) b + 4p^2.  If p^2-10p-4 >= 0 all coefficients >= 0
    # (and 4p^2 > 0).  Otherwise need g(p) = (p^2-10p-4)^2 - 16(4p^2+8p+16) < 0.
    m = fmpq_poly([-4, -10, 1])
    g = m * m - 16 * fmpq_poly([16, 8, 4])
    mr = [r for r in real_roots(m) if r.lower() > 0]
    assert len(mr) == 1
    pstar = mr[0]
    gr = [r for r in real_roots(g) if r.upper() > 0]
    # g must have no root in (0, pstar): all positive roots of g lie above pstar
    assert all(r.lower() > pstar.upper() for r in gr), (gr, pstar)
    assert g(fmpq(1)) < 0
    return True


def main():
    t0 = time.time()
    ctx3 = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'lex')
    c2 = flint.fmpq_mpoly_ctx.get(('b', 'p'), 'lex')
    c1 = flint.fmpq_mpoly_ctx.get(('z',), 'lex')
    l1 = parse(open('sliceE_l1.txt').read(), ctx3)
    disc = l1.discriminant('q')
    c, fs = disc.factor()
    D3 = [f for f, e in fs if f.total_degree() == 48][0]
    others = sorted(str(f) for f, e in fs if f.total_degree() != 48)
    print("disc_q factors besides D48:", others)
    B, P = c2.gens()
    D = D3.compose(B, P, c2.constant(0), ctx=c2)
    assert check_aux()
    print("aux polys E3, Q4 positive on quadrant: ok")
    Z = c1.gen(0)
    # projection to b
    dp = pickle.load(open(sys.argv[1], 'rb')) if len(sys.argv) > 1 else None
    if dp is not None:
        projfacs = [parse(s, c2) for s, e in dp['disc']]
    else:
        projfacs = [f for f, e in D.discriminant('p').factor()[1]]
    degp = int(D.degrees()[1])
    lc = sum((c2.from_dict({(int(k[0]), 0): v}) for k, v in D.to_dict().items() if int(k[1]) == degp), c2.constant(0))
    projfacs += [lc, D.compose(B, 2 + B), D.compose(B, c2.constant(0))]
    broots = []
    for f in projfacs:
        u = uni(f.compose(Z, c1.constant(0), ctx=c1))
        if u.degree() <= 0:
            continue
        broots += [r for r in real_roots(u) if r.upper() > 0]
    broots.sort(key=lambda a: float(a.mid()))
    # merge identical roots (same algebraic number from different factors can't happen for
    # distinct irreducibles, but guard anyway)
    for a, b_ in zip(broots, broots[1:]):
        assert a.upper() < b_.lower(), ("overlap", a, b_)
    assert all(r.lower() > 0 for r in broots)
    bs = samples_from_roots(broots)
    print("critical b values:", len(broots), " b-samples:", len(bs), " %.1fs" % (time.time() - t0), flush=True)
    total = 0
    bad = []
    for b0 in bs:
        u = uni(D.compose(c1.constant(b0), Z, ctx=c1))
        proots = [r for r in real_roots(u) if r.upper() > 0]
        line = flint.arb(2 + b0)
        proots.append(line)
        proots.sort(key=lambda a: float(a.mid()))
        for a, b_ in zip(proots, proots[1:]):
            assert a.upper() < b_.lower(), ("p overlap", b0)
        assert all(r.lower() > 0 for r in proots)
        ps = samples_from_roots(proots)
        for p0 in ps:
            n = count_q_roots(l1, b0, p0, ctx3, c1)
            total += 1
            if n != 0:
                bad.append((b0, p0, n))
    print("2-cells sampled:", total, " cells with a root:", len(bad), " %.1fs" % (time.time() - t0))
    if bad:
        print(bad[:10])
    else:
        print("RESULT: N(b,p) = 0 on every open cell, so l1 >= 0 on R.")


if __name__ == "__main__":
    main()
