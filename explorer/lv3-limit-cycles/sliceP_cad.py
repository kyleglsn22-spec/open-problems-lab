"""Slice P (equal self-limitation + equal predation pressure), step 1: sign of L1.

Slice P:  A = [[1, -u, c], [c, 1, -v], [-w, c, 1]],  u, v, w, c > 0  (c = common predation
pressure, u, v, w = conversion efficiencies), w fixed by the Hopf condition
    w (u v + 2c) = c^3 - 2c(u+v) - 8.
Hopf points of the family <-> region RP = {c, v > 0, 0 < u < U(c,v)}, U = (c^3 - 8 - 2cv)/(2c).

The essential factor of L1 is l1P(c,v,u) (dp_l1.txt), and l1P(u,v,c) = -l1E(-c,-v,-u) where l1E
is slice E's polynomial (checked below), so the computation is the same algebra on a mirrored
region.  We decompose the (c,v) base cylindrically with respect to all walls (disc_u, lc_u,
l1P at u = 0 and at u = U, and g = c^3 - 8 - 2cv), sample every open 2-cell inside the base
region, and check at each sample: no root of l1P in (0, U) and l1P > 0 at the fibre midpoint.
Then l1P > 0 on a dense open subset of RP, so l1P >= 0 on RP.
"""
import sys, time, itertools
import flint
from polyio import parse
from sliceE_cad import uni, real_roots, samples_from_roots

fmpq = flint.fmpq


def factors(f):
    return [g for g, e in f.factor()[1] if g.total_degree() > 0]


def main():
    t0 = time.time()
    c3 = flint.fmpq_mpoly_ctx.get(('c', 'v', 'u'), 'lex')
    c2 = flint.fmpq_mpoly_ctx.get(('c', 'v'), 'lex')
    c1 = flint.fmpq_mpoly_ctx.get(('z',), 'lex')
    C, V = c2.gens()
    Z = c1.gen(0)
    h = parse(open('dp_l1.txt').read(), c3)
    # mirror identity with slice E
    ce = flint.fmpq_mpoly_ctx.get(('b', 'p', 'q'), 'lex')
    lE = parse(open('sliceE_l1.txt').read(), ce)
    c, v, u = c3.gens()
    assert h == -lE.compose(-c, -v, -u, ctx=c3), "mirror identity"
    print("mirror identity l1P(c,v,u) = -l1E(-c,-v,-u): ok")
    du = int(h.degrees()[2])
    two = lambda f: f.compose(C, V, c2.constant(0), ctx=c2)
    g = C**3 - 8 - 2 * C * V
    walls = []
    walls += factors(two(h.discriminant('u')))
    walls += factors(two(sum((c3.from_dict({(int(k[0]), int(k[1]), 0): val}) for k, val in h.to_dict().items() if int(k[2]) == du), c3.constant(0))))
    walls += factors(two(h.compose(c, v, c3.constant(0))))
    N = c**3 - 8 - 2 * c * v
    hU = sum((c3.from_dict({(int(k[0]), int(k[1]), 0): val}) * N**int(k[2]) * (2 * c)**(du - int(k[2]))
              for k, val in h.to_dict().items()), c3.constant(0))
    walls += factors(two(hU))
    walls += [g]
    # dedupe
    uniq = []
    for w in walls:
        if not any(w == x or w == -x for x in uniq):
            uniq.append(w)
    walls = [w for w in uniq if int(w.degrees()[1]) > 0 or True]
    print("walls:", [w.degrees() for w in walls], flush=True)
    # projection to c
    proj = []
    for w in walls:
        dv = int(w.degrees()[1])
        if dv == 0:
            proj.append(w)
            continue
        proj += factors(sum((c2.from_dict({(int(k[0]), 0): val}) for k, val in w.to_dict().items() if int(k[1]) == dv), c2.constant(0)))
        proj += factors(w.compose(C, c2.constant(0)))
        if dv >= 2:
            proj += factors(w.discriminant('v'))
    for w1, w2 in itertools.combinations([w for w in walls if int(w.degrees()[1]) > 0], 2):
        r = w1.resultant(w2, 'v')
        if r != 0:
            proj += factors(r)
    print("projection factors:", len(proj), " %.0fs" % (time.time() - t0), flush=True)
    croots = []
    for f in proj:
        up = uni(f.compose(Z, c1.constant(0), ctx=c1))
        croots += [x for x in real_roots(up) if x.upper() > 0]
    croots.sort(key=lambda a: float(a.mid()))
    dedup = []
    for x in croots:
        if dedup and not (dedup[-1].upper() < x.lower()):
            # same algebraic number from two factors can only happen for equal factors; check
            assert x.overlaps(dedup[-1])
            continue
        dedup.append(x)
    croots = dedup
    cs = samples_from_roots(croots)
    print("critical c values:", len(croots), " c-samples:", len(cs), flush=True)
    cells = 0
    for c0 in cs:
        vr = []
        for w in walls:
            up = uni(w.compose(c1.constant(c0), Z, ctx=c1))
            if up.degree() > 0:
                vr += [x for x in real_roots(up) if x.upper() > 0]
        vr.sort(key=lambda a: float(a.mid()))
        for a, b_ in zip(vr, vr[1:]):
            assert a.upper() < b_.lower(), ("v overlap", c0)
        for v0 in samples_from_roots(vr):
            Uv = (c0**3 - 8 - 2 * c0 * v0) / (2 * c0)
            if Uv <= 0:
                continue
            cells += 1
            fu = uni(h.compose(c1.constant(c0), c1.constant(v0), Z, ctx=c1))
            rs = [x for x in real_roots(fu) if x.upper() > 0 and x.lower() < Uv]
            for x in rs:
                assert x.lower() > 0 and x.upper() < Uv, "ambiguous root at wall"
            assert not rs, ("root in fibre", c0, v0)
            assert fu(Uv / 2) > 0, ("negative", c0, v0)
    print("open 2-cells in the base region sampled:", cells, " %.0fs" % (time.time() - t0))
    print("RESULT: l1P > 0 on every open cell, so l1P >= 0 on RP (L1 <= 0 on slice P).")


if __name__ == "__main__":
    main()
