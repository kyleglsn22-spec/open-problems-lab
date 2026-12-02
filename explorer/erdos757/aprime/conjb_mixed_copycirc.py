"""Door accounting for a single F7 copy together with the sparsity circuit when P is not inside S0 (DOORS.md
section 14).

Setting (Lemma MX3, DOORS.md section 14): H+ has exactly two obstructions, the F7 copy F on P and the circuit C0 on
S0, with P n S0 = X = efx = 135 (WLOG; 246 is symmetric, and efx through the centre 0 or any Q8 edge is dead), and no
edge inside P u S0 other than F and C0. Each point of X has degree exactly 3: two F-edges (one of them efx) and one
circuit edge into S1 = S0 - X, which is a one-door link of the door x. The doors 0, 2, 4, 6 carry any number of
one-door links (all their pairs are covered by F-edges, so there are no two-door links).
The outside (everything but F, with S1 in it) is ONE possibly disconnected piece R of slack s >= 0, and C[E] =
c(links with doors in E). Exact formula: a(D) + s + t - 9 C[complement of D] <= -2, a(D) = 26 - 9 tau_F(D).
Constraints: as in conjb_mixed_f7f7.py ((c), (V), (F), (FP), (P), (MT), (X), (EQ)), plus
  (SUB, arg L) sub-webs R + (links of E') + Gam of L, Gam <= F - efx;
  (DEL, arg delK) deletions U of at most K points of P that contain a point of X (H+ - U lies in L, so it is in Q),
       with the exact drop j. With U = {x, d} these cap every door d at degree 8, so MAXM = 8 does not bind.
No Lemma V2 is used (a pair meeting both obstructions would need a point of S1, which is outside the model).
Ablations: noeq noF noFP noP noMT noX; relax replaces -2 by +6.
usage: python3 conjb_mixed_copycirc.py [L] [delK] [s=N] [blocks0] [pieces] [no...] [relax]   |   python3 conjb_mixed_copycirc.py mx3
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from ortools.sat.python import cp_model
from conjb_doorlp import tau_with, subsets

K = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
NP = 7
DOORS = (0, 1, 2, 3, 4, 5, 6)   # every point of P is a door (sorted: E keys are sorted tuples)
FIXED = {1: 1, 3: 1, 5: 1}   # each X point: exactly one circuit edge into S1
kdeg = {v: sum(v in e for e in K) for v in range(NP)}
CROSS = []
MAXM = int(os.environ.get("MAXM", 8))   # the deletion {x, d} caps every door at degree 8
SH = 6 if 'relax' in sys.argv[1:] else -2   # s(H+); 'relax' replaces -2 by +6 (non-vacuity check)
OFF = set(a for a in sys.argv[1:] if a.startswith('no'))   # ablations: noV2 noF noFP noP noMT noX noeq
NOEQ = 'noeq' in sys.argv[1:] or 'relax' in sys.argv[1:]


def tau_table(Gam):
    """tauG[D] = least cover of the edges Gam (points 0..10) that contains the door set D, for every D <= DOORS."""
    INF = 99
    best = [INF] * (1 << NP)
    for S in range(1 << NP):
        if all(any(S >> x & 1 for x in e) for e in Gam): best[S] = bin(S).count("1")
    for b in range(NP):  # superset minimum
        for S in range(1 << NP):
            if not S >> b & 1: best[S] = min(best[S], best[S | 1 << b])
    return {D: best[sum(1 << x for x in D)] for D in subsets(DOORS)}


EFX = (1, 3, 5)


def subweb_gams(mode):
    out = []
    rest = [e for e in K if e != EFX]
    for r in range(len(rest) + 1):
        for G in itertools.combinations(rest, r):
            if mode in ("L", "both"): out.append(G)
    return out


def solve(fix_s=None, sub=None, xforced=True, dele=0):
    m = cp_model.CpModel()
    M = {d: m.NewIntVar(FIXED.get(d, 0), FIXED.get(d, MAXM), f"m{d}") for d in DOORS}
    X = {p: m.NewBoolVar(f"x{p}") for p in CROSS}
    s = m.NewIntVar(0, 300, "s")
    if fix_s is not None: m.Add(s == fix_s)
    deg = {d: kdeg[d] + M[d] + sum(X[p] for p in CROSS if d in p) for d in DOORS}
    for (v, w) in CROSS:
        if 'noV2' not in OFF: m.Add(deg[v] + deg[w] <= 10 + X[(v, w)])
    Es = list(subsets(DOORS))
    one = {E: sum(M[d] for d in E) for E in Es}
    two = {E: sum(X[p] for p in CROSS if p[0] in E and p[1] in E) for E in Es}
    C = {E: m.NewIntVar(0, 100, "") for E in Es}
    m.Add(C[()] == 0)
    t = sum(M.values()) + sum(X.values())
    for E in Es:
        m.Add(C[E] <= one[E] + two[E])
        for d in DOORS:
            if d in E: continue
            E2 = tuple(sorted(E + (d,)))
            m.Add(C[E2] >= C[E]); m.Add(C[E2] <= C[E] + one[E2] - one[E] + two[E2] - two[E])
        nonempty = m.NewBoolVar(""); m.Add(one[E] + two[E] >= 1).OnlyEnforceIf(nonempty); m.Add(one[E] + two[E] == 0).OnlyEnforceIf(nonempty.Not())
        # (V) in two forms. Leaf form: each link gets its own new door point(s); this web has one[E] + 2 two[E] new
        # points, so T* applies to it only when that is at most 8 (it is then smaller than H+): slack >= 1.
        # Real-door form: R + U(E) with the actual doors (at most 8 new points, inside L): slack >= 0, and the
        # forced-door bounds below apply to it.
        leaf = s + 4 * one[E] + 7 * two[E] - 9 * C[E]
        smallleaf = m.NewBoolVar(""); m.Add(one[E] + 2 * two[E] <= 8).OnlyEnforceIf(smallleaf); m.Add(one[E] + 2 * two[E] >= 9).OnlyEnforceIf(smallleaf.Not())
        m.Add(leaf >= 1).OnlyEnforceIf([nonempty, smallleaf])
        hasl = {}
        for d in DOORS:
            nl_d = M[d] + sum(X[p] for p in CROSS if d in p and p[0] in E and p[1] in E) if d in E else 0
            if d in E:
                hb = m.NewBoolVar(""); m.Add(nl_d >= 1).OnlyEnforceIf(hb); m.Add(nl_d == 0).OnlyEnforceIf(hb.Not()); hasl[d] = hb
        sv = s + 3 * sum(hasl.values()) + one[E] + two[E] - 9 * C[E]
        m.Add(sv >= 0)
        # forced points of R + U(E): a door d of E carrying a link of U(E) lies in no minimum transversal iff
        # c(E - d) = c(E) (a cover through d costs tau(R) + 1 + c(U(E - d))). One point per door, however many links.
        fparts = []
        for d in E:
            Ed = tuple(x for x in E if x != d)
            b = m.NewBoolVar(""); m.Add(C[Ed] == C[E]).OnlyEnforceIf(b); m.Add(C[Ed] != C[E]).OnlyEnforceIf(b.Not())
            nl = M[d] + sum(X[p] for p in CROSS if d in p and p[0] in E and p[1] in E)
            h = m.NewBoolVar(""); m.Add(nl >= 1).OnlyEnforceIf(h); m.Add(nl == 0).OnlyEnforceIf(h.Not())
            y = m.NewBoolVar(""); m.AddBoolAnd([b, h]).OnlyEnforceIf(y); m.AddBoolOr([b.Not(), h.Not(), y])
            fparts.append(y)
        f = sum(fparts)
        for thr, low in (() if 'noF' in OFF else ((1, 3), (2, 6), (3, 7))):
            g = m.NewBoolVar(""); m.Add(f >= thr).OnlyEnforceIf(g); m.Add(f < thr).OnlyEnforceIf(g.Not())
            m.Add(sv >= low).OnlyEnforceIf(g)
    # (FP) s = 0: R is a union of blocks, so c = 0 on at most two links; (P) a single link with c >= 1 is forced
    z = m.NewBoolVar(""); m.Add(s == 0).OnlyEnforceIf(z); m.Add(s >= 1).OnlyEnforceIf(z.Not())
    for E in Es:
        small = m.NewBoolVar(""); m.Add(one[E] + two[E] <= 2).OnlyEnforceIf(small); m.Add(one[E] + two[E] >= 3).OnlyEnforceIf(small.Not())
        if 'noFP' not in OFF: m.Add(C[E] == 0).OnlyEnforceIf([z, small])
        single1 = m.NewBoolVar(""); m.Add(one[E] == 1).OnlyEnforceIf(single1); m.Add(two[E] == 0).OnlyEnforceIf(single1)
        pos = m.NewBoolVar(""); m.Add(C[E] >= 1).OnlyEnforceIf(pos); m.Add(C[E] == 0).OnlyEnforceIf(pos.Not())
        if 'noP' not in OFF: m.Add(s >= 6).OnlyEnforceIf([single1, pos])
        single2 = m.NewBoolVar(""); m.Add(one[E] == 0).OnlyEnforceIf(single2); m.Add(two[E] == 1).OnlyEnforceIf(single2)
        if 'noP' not in OFF: m.Add(s >= 3).OnlyEnforceIf([single2, pos])
    if 'blocks0' in sys.argv[1:]:
        # Lemma B0 (DOORS.md section 16): at s = 0 the outside R is a union of 14-point blocks, S1 lies in one block B,
        # the links inside P u W number at most 2|W| + [B in W], and Hall (capacity 3 at B, 2 elsewhere) gives B exactly
        # the three X links (pair demands, never hard) and every other block at most two demands (Fact P). So C = 0.
        zb = m.NewBoolVar(""); m.Add(s == 0).OnlyEnforceIf(zb); m.Add(s >= 1).OnlyEnforceIf(zb.Not())
        for E in Es: m.Add(C[E] == 0).OnlyEnforceIf(zb)
    if 'pieces' in sys.argv[1:]:
        # Outside split (DOORS.md section 17): R = 14-point blocks + one part N of slack s. A link is block-only when
        # all its outside points lie in blocks; those cost 0 (step 2-5 of Lemma B0 with N added: the count
        # lambda(W) <= 2|W| + [B in W] is unchanged). The other links (N-links, Mn[d] at door d) get one representative
        # point in N each; forcing the set A of representatives costs c <= tau(N - A) + |A| - tau(N), and N - A is a
        # sub-web of L, so 9c <= s + 6|A| - e_N(A). For s <= 2, N has no isolated point, so e_N(A) >= |A|/3.
        Mn = {d: m.NewIntVar(0, MAXM, "") for d in DOORS}
        for d in DOORS: m.Add(Mn[d] <= M[d])
        zb = m.NewBoolVar(""); m.Add(s == 0).OnlyEnforceIf(zb); m.Add(s >= 1).OnlyEnforceIf(zb.Not())
        sm = m.NewBoolVar(""); m.Add(s <= 2).OnlyEnforceIf(sm); m.Add(s >= 3).OnlyEnforceIf(sm.Not())
        for E in Es:
            kn = sum(Mn[d] for d in E)
            m.Add(C[E] <= kn)
            m.Add(9 * C[E] <= s + 6 * kn)
            m.Add(27 * C[E] <= 3 * s + 17 * kn).OnlyEnforceIf(sm)
        m.Add(sum(Mn.values()) == 0).OnlyEnforceIf(zb)
    hits = []
    for D in Es:
        E = tuple(d for d in DOORS if d not in D)
        aD = 26 - 9 * tau_with(NP, K, D)
        m.Add(aD + s + t - 9 * C[E] <= SH)
        b = m.NewBoolVar(""); m.Add(aD + s + t - 9 * C[E] == SH).OnlyEnforceIf(b); hits.append(b)
    if not NOEQ: m.AddBoolOr(hits)
    # (MT) a private point lying in no minimum transversal of H+ has degree <= 3 (idea seat: H+ - v has the single
    # obstruction of the other copy, L - v is in Q, and (S1) on L - v). tau(H+) - tau(R) = min over D of
    # tau_K(D) + c(E); through v: the same minimum over D containing v.
    terms = {}
    for D in Es:
        E = tuple(d for d in DOORS if d not in D)
        terms[D] = tau_with(NP, K, D) + C[E]
    g = m.NewIntVar(0, 200, ""); m.AddMinEquality(g, list(terms.values())); gH = g
    for v in DOORS:
        gv = m.NewIntVar(0, 200, ""); m.AddMinEquality(gv, [terms[D] for D in Es if v in D])
        big = m.NewBoolVar(""); m.Add(deg[v] >= 4).OnlyEnforceIf(big); m.Add(deg[v] <= 3).OnlyEnforceIf(big.Not())
        if 'noMT' not in OFF: m.Add(gv == g).OnlyEnforceIf(big)
    if sub:
        for Gam in subweb_gams(sub):
            if not Gam: continue
            tg = tau_table(Gam)
            gp = set(x for e in Gam for x in e)
            for Ep in Es:
                if not Ep and len(Gam) == 0: continue
                nnew = len(set(Ep) | gp)
                gs = m.NewIntVar(0, 30, "")   # own name: g is the H+ minimum, used by the deletions below
                m.AddMinEquality(gs, [tg[D] + C[tuple(x for x in Ep if x not in D)] for D in subsets(Ep)])
                m.Add(s + 3 * nnew + one[Ep] + two[Ep] + len(Gam) - 9 * gs >= 0)
    if xforced and 'noX' not in OFF:
        Lm = [e for e in K if e != EFX]
        tl = tau_table(Lm)
        gL = m.NewIntVar(0, 30, ""); m.AddMinEquality(gL, [tl[D] + C[tuple(x for x in DOORS if x not in D)] for D in Es])
        for v in EFX:
            tv = tau_table(Lm + [(v, v, v)])
            gv = m.NewIntVar(0, 30, ""); m.AddMinEquality(gv, [tv[D] + C[tuple(x for x in DOORS if x not in D)] for D in Es])
            m.Add(gv >= gL + 1)
    if dele:
        # point deletions U meeting both copies: H+ - U has no F7/Q8 copy and is sparse, so it is in Q with fewer points.
        # tau(H+ - U) - tau(R) = min over D <= DOORS - U of tau_{K - U}(D) + c(U(E)), E = DOORS - U - D (links meeting U
        # are gone, and U(E) are exactly the links with all doors in E). So j = g - g_U exactly, and
        # s(H+ - U) = -2 - 3|U| - e(U) + 9j >= 0, with >= 3 / 6 / 7 for 1 / 2 / 3 forced points of K - U.
        gfull = gH
        for r in range(1, dele + 1):
            for U in itertools.combinations(range(NP), r):
                if not set(U) & set(EFX): continue   # H+ - U must lie in L
                KU = [e for e in K if not set(e) & set(U)]
                eKU = len(K) - len(KU)
                rest = tuple(d for d in DOORS if d not in U)
                tu = tau_table(KU)
                def gmin(must=None):
                    opts = []
                    for D in subsets(rest):
                        if must is not None and must not in D and must not in DOORS:
                            pass
                        E = tuple(x for x in rest if x not in D)
                        if must is None:
                            opts.append(tu[D] + C[E])
                        elif must in DOORS:
                            if must in D: opts.append(tu[D] + C[E])
                        else:
                            opts.append(tau_table(KU + [(must, must, must)])[D] + C[E])
                    v = m.NewIntVar(0, 40, ""); m.AddMinEquality(v, opts); return v
                gU = gmin()
                links_meet = t - one[rest] - two[rest]
                sv = SH - 3 * len(U) - eKU - links_meet + 9 * (gfull - gU)
                m.Add(sv >= 0)
                fl = []
                for p in range(NP):
                    if p in U or not any(p in e for e in KU): continue
                    gp = gmin(p)
                    b = m.NewBoolVar(""); m.Add(gp >= gU + 1).OnlyEnforceIf(b); m.Add(gp <= gU).OnlyEnforceIf(b.Not()); fl.append(b)
                for thr, low in (() if 'noF' in OFF else ((1, 3), (2, 6), (3, 7))):
                    h = m.NewBoolVar(""); m.Add(sum(fl) >= thr).OnlyEnforceIf(h); m.Add(sum(fl) < thr).OnlyEnforceIf(h.Not())
                    m.Add(sv >= low).OnlyEnforceIf(h)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = 600; sol.parameters.num_workers = 4
    r = sol.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {"s": sol.Value(s), "m": {d: sol.Value(M[d]) for d in DOORS}, "x": [p for p in CROSS if sol.Value(X[p])],
                "c(all)": sol.Value(C[DOORS])}
    return "INFEASIBLE" if r == cp_model.INFEASIBLE else "UNKNOWN"


def mx3():
    """Lemma MX3 checks: (a) for every copy (F7, Q8) and efx edge, the only I with efx <= I < P and e_I >= |I| - 2 is
    I = efx; (b) copy degrees, and the edges all of whose points have copy-degree 2."""
    from conjb_doorlp import F7, Q8
    for name, E, n in [('F7', F7, 7), ('Q8', Q8, 8)]:
        for efx in E:
            Is = [I for r in range(3, n) for I in itertools.combinations(range(n), r)
                  if set(efx) <= set(I) and sum(set(e) <= set(I) for e in E) >= len(I) - 2]
            print(name, 'efx', efx, 'sets I with e_I >= |I| - 2:', Is)
        deg = {v: sum(v in e for e in E) for v in range(n)}
        print(name, 'copy degrees', deg, '| edges with all points of copy-degree 2:',
              [e for e in E if all(deg[v] == 2 for v in e)])


if __name__ == "__main__":
    if 'mx3' in sys.argv[1:]:
        mx3(); sys.exit()
    sub = next((a for a in sys.argv[1:] if a in ("L", "P", "both")), None)
    print("sub-webs:", sub, flush=True)
    dele = next((int(a[3:]) for a in sys.argv[1:] if a.startswith('del')), 0)
    print('deletions up to size', dele, flush=True)
    fs = next((int(a[2:]) for a in sys.argv[1:] if a.startswith('s=')), None)
    print('fixed s:', fs, '| blocks0:', 'blocks0' in sys.argv[1:], flush=True)
    print(solve(fix_s=fs, sub=sub, dele=dele), flush=True)
