"""Door accounting for the 11-point F7+F7 double core (DOORS.md section 13).

K = {012, 034, 056, 135, 178, 246, 379, 5 7 10, 8 9 10}, efx = 135: two F7 copies (centres 0 and 7) sharing only efx.
Its F7/Q8 obstructions are exactly these two copies (no third copy fits, conjb_mixed_four.py). H+ may in addition
have its sparsity circuit (which contains efx): arg circ keeps only the deletions U that contain a point of X (so
H+ - U lies in L and is in Q), and V2 must then be switched off with noV2; sub-webs of L (arg L) stay valid.
- Points 1, 3, 5 (X) have K-degree 3, so by Lemma XD they carry no outside edge.
- Private points P1 = {0, 2, 4, 6}, P2 = {7, 8, 9, 10} (the doors). Every pair inside P1 or inside P2 is covered by a
  K-edge, so an outside edge meets K in one door (one-door link, m_d of them at d) or in a cross pair (v, w), v in P1,
  w in P2 (two-door link {v, w, y}, at most one per pair, x_vw in {0, 1}).
- (V2) Lemma V2 with U = {v, w}, v in P1, w in P2: deg v + deg w <= 10 + x_vw. This caps every door at 6 one-door
  links, so MAXM = 8 does not bind.
The outside is treated as ONE possibly disconnected piece R with slack s >= 0. For a door set E let U(E) be the links
with all their doors in E, and C[E] = c(U(E)) = tau(R + U(E)) - tau(R) with doors excluded. For every door set D
(E = the other doors), tau(H+) = tau(R) + min_D (tau_K(D) + C[E]), so with a(D) = 42 - 9 tau_K(D) and t links:
  (EX) a(D) + s + t - 9 C[E] <= -2 for all D, and (EQ) equality for some D.
Constraints on the 256 values C[E] (each a valid relaxation):
  (c)  C[()] = 0; C[E] <= C[E + d] <= C[E] + (links added); C[E] <= |U(E)|.
  (V)  real-door form: s + 3 (doors of E carrying a link) + |U(E)| - 9 C[E] >= 0 (R + U(E) is a sub-web of L);
       leaf form (each link its own new door points): s + 4 one + 7 two - 9 C[E] >= 1 when U(E) is nonempty and
       one + 2 two <= 8 (only then is the leaf web smaller than H+, so that T* applies).
  (F)  a door d of E carrying a link of U(E) is forced in R + U(E) iff C[E - d] = C[E]; 1 / 2 / 3 forced doors give
       real-door slack >= 3 / 6 / 7 (one point per door, however many links it carries).
  (FP) s = 0: C = 0 on any set of at most two links. (P) a single link with C >= 1 forces s >= 6 (one-door) or 3.
  (MT) a door of H+-degree >= 4 lies in some minimum transversal of H+ (idea seat).
  (X)  each point of X is forced in L.
  (SUB, arg L) for every Gam <= K - efx and door set E', G = R + U(E') + Gam is a sub-web of L, so it is in Q:
       s + 3 |E' u pts(Gam)| + |U(E')| + |Gam| - 9 g >= 0, g = min over D <= E' of tau_Gam(D) + C[E' - D]
       (doors of E' with no link count as isolated points, which only weakens the bound).
       Arg P adds the Gam that keep efx but miss a private edge of each copy; arg both uses both kinds.
  (DEL, arg delK) for every U of at most K points of K meeting both copies, H+ - U is in Q with fewer points, and
       s(H+ - U) = -2 - 3|U| - e(U) + 9j >= 0 with the EXACT drop j = g - g_U, g_U the same minimum for H+ - U
       (links meeting U removed); plus the forced-point bounds for points of K - U. With K = 1 these are U = {1},
       {3}, {5}.
circ: H+ may have a circuit (deletions must contain an X point; use with noV2 and L).
blocks (sparse case only): R = 14-point blocks + non-block part N; block links are free (at most 2 per block, Fact P),
  C counts N-links only, s = 0 empties N, and 9 C <= s + 6|A| - e(A) with e(A) >= |A|/3 (deleting representatives).
Ablations: noeq noV2 noF noFP noP noMT noX drop one family each; relax replaces -2 by +6 (non-vacuity check).
usage: python3 conjb_mixed_f7f7.py [L|P|both] [delK] [circ] [blocks] [no...] [relax]
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from ortools.sat.python import cp_model
from conjb_doorlp import tau_with, subsets

K = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 7, 8), (2, 4, 6), (3, 7, 9), (5, 7, 10), (8, 9, 10)]
P1, P2 = (0, 2, 4, 6), (7, 8, 9, 10)
DOORS = P1 + P2
kdeg = {v: sum(v in e for e in K) for v in range(11)}
CROSS = [(v, w) for v in P1 for w in P2]
MAXM = int(os.environ.get("MAXM", 8))   # Lemma V2 caps every door at 6 links, so 8 does not bind
SH = 6 if 'relax' in sys.argv[1:] else -2   # s(H+); 'relax' replaces -2 by +6 (non-vacuity check)
OFF = set(a for a in sys.argv[1:] if a.startswith('no'))   # ablations: noV2 noF noFP noP noMT noX noeq
BLOCKS = 'blocks' in sys.argv[1:]   # sparse case only
NOEQ = 'noeq' in sys.argv[1:] or 'relax' in sys.argv[1:]


def tau_table(Gam):
    """tauG[D] = least cover of the edges Gam (points 0..10) that contains the door set D, for every D <= DOORS."""
    INF = 99
    best = [INF] * 2048
    for S in range(2048):
        if all(any(S >> x & 1 for x in e) for e in Gam): best[S] = bin(S).count("1")
    for b in range(11):  # superset minimum
        for S in range(2048):
            if not S >> b & 1: best[S] = min(best[S], best[S | 1 << b])
    return {D: best[sum(1 << x for x in D)] for D in subsets(DOORS)}


EFX = (1, 3, 5)
PRIV1 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (2, 4, 6)]
PRIV2 = [(1, 7, 8), (3, 7, 9), (5, 7, 10), (8, 9, 10)]


def subweb_gams(mode):
    out = []
    rest = [e for e in K if e != EFX]
    for r in range(len(rest) + 1):
        for G in itertools.combinations(rest, r):
            if mode in ("L", "both"): out.append(G)
            if mode in ("P", "both") and any(e not in G for e in PRIV1) and any(e not in G for e in PRIV2):
                out.append(G + (EFX,))
    return out


def solve(fix_s=None, sub=None, xforced=True, dele=0):
    m = cp_model.CpModel()
    M = {d: m.NewIntVar(0, MAXM, f"m{d}") for d in DOORS}
    X = {p: m.NewBoolVar(f"x{p}") for p in CROSS}
    s = m.NewIntVar(0, 300, "s")
    if fix_s is not None: m.Add(s == fix_s)
    deg = {d: kdeg[d] + M[d] + sum(X[p] for p in CROSS if d in p) for d in DOORS}
    for (v, w) in CROSS:
        if 'noV2' not in OFF: m.Add(deg[v] + deg[w] <= 10 + X[(v, w)])
    Es = list(subsets(DOORS))
    one = {E: sum(M[d] for d in E) for E in Es}
    two = {E: sum(X[p] for p in CROSS if p[0] in E and p[1] in E) for E in Es}
    # arg blocks (sparse case only; idea seat): R = (14-point blocks) + (non-block pieces N, each of slack >= 1, so
    # s = slack of N). K is a tight set of H+, so a piece with k links has k <= |piece| - e[piece]: a block takes at
    # most 2 links, and by Fact P any two points of a block lie in a common minimum transversal, so block links never
    # cost anything. Hence C counts only the N-links (Mn, Xn), and s = 0 means N is empty.
    if BLOCKS:
        Mn = {d: m.NewIntVar(0, MAXM, "") for d in DOORS}; Xn = {p: m.NewBoolVar("") for p in CROSS}
        for d in DOORS: m.Add(Mn[d] <= M[d])
        for p in CROSS: m.Add(Xn[p] <= X[p])
        onen = {E: sum(Mn[d] for d in E) for E in Es}
        twon = {E: sum(Xn[p] for p in CROSS if p[0] in E and p[1] in E) for E in Es}
        zz = m.NewBoolVar(""); m.Add(s == 0).OnlyEnforceIf(zz); m.Add(s >= 1).OnlyEnforceIf(zz.Not())
        m.Add(onen[Es[-1]] + twon[Es[-1]] == 0).OnlyEnforceIf(zz)
    else:
        onen, twon = one, two
    C = {E: m.NewIntVar(0, 100, "") for E in Es}
    m.Add(C[()] == 0)
    t = sum(M.values()) + sum(X.values())
    for E in Es:
        m.Add(C[E] <= onen[E] + twon[E])
        if BLOCKS:
            # idea seat (deleting representatives A from N): 9 c_A <= s + 6|A| - e(A), e(A) >= |A|/3, |A| <= N-links
            kn = onen[E] + twon[E]
            m.Add(27 * C[E] <= 3 * s + 17 * kn)
        for d in DOORS:
            if d in E: continue
            E2 = tuple(sorted(E + (d,)))
            m.Add(C[E2] >= C[E]); m.Add(C[E2] <= C[E] + onen[E2] - onen[E] + twon[E2] - twon[E])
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
    hits = []
    for D in Es:
        E = tuple(d for d in DOORS if d not in D)
        aD = 42 - 9 * tau_with(11, K, D)
        m.Add(aD + s + t - 9 * C[E] <= SH)
        b = m.NewBoolVar(""); m.Add(aD + s + t - 9 * C[E] == SH).OnlyEnforceIf(b); hits.append(b)
    if not NOEQ: m.AddBoolOr(hits)
    # (MT) a private point lying in no minimum transversal of H+ has degree <= 3 (idea seat: H+ - v has the single
    # obstruction of the other copy, L - v is in Q, and (S1) on L - v). tau(H+) - tau(R) = min over D of
    # tau_K(D) + c(E); through v: the same minimum over D containing v.
    terms = {}
    for D in Es:
        E = tuple(d for d in DOORS if d not in D)
        terms[D] = tau_with(11, K, D) + C[E]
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
        c1 = set(range(7)); c2 = {1, 3, 5, 7, 8, 9, 10}
        for r in range(1, dele + 1):
            for U in itertools.combinations(range(11), r):
                if not (set(U) & c1 and set(U) & c2): continue
                if 'circ' in sys.argv[1:] and not set(U) & set(EFX): continue   # must also break the circuit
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
                for p in range(11):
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


if __name__ == "__main__":
    sub = next((a for a in sys.argv[1:] if a in ("L", "P", "both")), None)
    print("sub-webs:", sub, flush=True)
    dele = next((int(a[3:]) for a in sys.argv[1:] if a.startswith('del')), 0)
    print('deletions up to size', dele, flush=True)
    print(solve(sub=sub, dele=dele), flush=True)
