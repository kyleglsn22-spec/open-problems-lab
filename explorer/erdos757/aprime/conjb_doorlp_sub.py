"""CONJB Parts II/III, one-door links: the door accounting plus SUB-WEB constraints (idea seat's suggestion).

Setting as in conjb_doorlp.py. The copy F (F7 or Q8) on P contains efx (otherwise L would contain F), and H+[P] = F,
so L[P] = F - efx. Hence for every set V of links and every subfamily Gam of the edges of F - efx,
    G(V, Gam) = R + (link edges of V) + Gam
is a sub-web of L. It is in Q by heredity (no F7/Q8 or sparsity certificate is needed) and has at most |L| < |H|
points, so (S1)/(S2) apply. With one piece R:
    tau(G) = tau(R) + g,  g = min over door sets D (doors of V) of tau_Gam(D) + c(V - D),
where tau_Gam(D) is the least set of points of P covering Gam and containing D. G has n_new = |doors(V) u pts(Gam)|
new points, so s(G) = s + 3 n_new + |V| + |Gam| - 9g. Constraints:
  (G0) s(G) >= 0, and >= 1 if some door of V lies in no Gam-edge (its component has a point of degree 1, not a block).
  (GF) points of P in G that lie in no minimum transversal of G ("forced"): f >= 1 gives s(G) >= 3, f >= 2 gives
       >= 6, f >= 3 gives >= 7 if G misses a point of P (then |G| < |L| and F3 holds for G), else >= 6.
  (X)  X = {e, f, x} is forced in L (S4): for v in X, the least cover of L through v costs one more than tau(L).
  (EQ) s(H+) = -2 exactly: some door set D'' attains a(D'') + beta(D'') = -2.
Together, (X) and (EQ) say s(L) = 6. All positions of efx among the copy edges and all door sets are tried. Only a
single outside piece is tested (every split already dies, DOORS.md section 4/6/7).
usage: python3 conjb_doorlp_sub.py [mixed] [noG] [noX]   (noG / noX drop (G0, GF) / (X, EQ), for ablation)
"""
import itertools, sys
from conjb_doorlp import F7, Q8, tau_with, subsets, feasible

MIXED = 'mixed' in sys.argv[1:]; NOG = 'noG' in sys.argv[1:]; NOX = 'noX' in sys.argv[1:]


def tau_gam(n, Gam, D):
    return tau_with(n, Gam, D) if Gam else len(D)


def make_extra(n, E, efx, used):
    Lp = [e for e in E if e != efx]
    X = efx

    def extra(m, S, C, j, L, Bj):
        links = tuple(sorted(L))
        def cvar(U): return C[j, tuple(sorted(U))]
        def mincost(V, Gam, must=None):
            """least cover cost over tau(R) of G(V, Gam) with point must (of P) in the cover."""
            opts = []
            for D in subsets(V):
                DD = set(D) | ({must} if must is not None else set())
                opts.append(tau_gam(n, Gam, tuple(sorted(DD))) + cvar([i for i in V if i not in DD]))
            v = m.NewIntVar(0, 20, ""); m.AddMinEquality(v, opts); return v
        if not NOG:
            for V in subsets(links):
                for r in range(len(Lp) + 1):
                    for Gam in itertools.combinations(Lp, r):
                        if not V and not Gam: continue
                        gp = set(x for e in Gam for x in e)
                        nnew = len(set(V) | gp)
                        g = mincost(V, Gam)
                        sv = S[j] + 3 * nnew + len(V) + len(Gam) - 9 * g
                        m.Add(sv >= (1 if set(V) - gp else 0))
                        fl = []
                        for p in sorted(set(V) | gp):
                            gpv = mincost(V, Gam, must=p)
                            b = m.NewBoolVar(""); m.Add(gpv >= g + 1).OnlyEnforceIf(b); m.Add(gpv <= g).OnlyEnforceIf(b.Not())
                            fl.append(b)
                        top = 7 if nnew < n else 6
                        for thr, low in ((1, 3), (2, 6), (3, top)):
                            h = m.NewBoolVar(""); m.Add(sum(fl) >= thr).OnlyEnforceIf(h); m.Add(sum(fl) < thr).OnlyEnforceIf(h.Not())
                            m.Add(sv >= low).OnlyEnforceIf(h)
        if not NOX:
            gL = mincost(links, tuple(Lp))
            for v in X:
                m.Add(mincost(links, tuple(Lp), must=v) >= gL + 1)
    return extra


def run():
    print("mixed:", MIXED, "| sub-web constraints (G0, GF):", not NOG, "| X forced + s(H+) = -2 exactly:", not NOX, flush=True)
    for name, E, n, W, special, tmin in [("F7", F7, 7, 26, [0], 5), ("Q8", Q8, 8, 30, [5, 6], 6)]:
        doors_all = [v for v in range(n) if v not in special]
        a = {D: W - 9 * tau_with(n, E, D) for D in subsets(tuple(doors_all))}
        total = surv = 0
        for efx in E:
            for t in range(tmin, len(doors_all) + 1):
                for used in itertools.combinations(doors_all, t):
                    au = {D: a[D] for D in subsets(used)}
                    ex = make_extra(n, E, efx, used)
                    def extra2(m, S, C, j, L, Bj, ex=ex, au=au, used=used):
                        ex(m, S, C, j, L, Bj)
                        if NOX: return
                        hits = []
                        for D in subsets(used):
                            U = tuple(i for i in used if i not in D)
                            b = m.NewBoolVar(""); m.Add(au[D] + S[j] + len(L) - 9 * C[j, U] == -2).OnlyEnforceIf(b)
                            hits.append(b)
                        m.AddBoolOr(hits)
                    total += 1
                    w = feasible(used, [list(used)], au, tripod=True, lg=True, mixed=MIXED, extra=extra2)
                    if w is not None:
                        surv += 1
                        print(f"{name} SURVIVES: efx {efx}, doors {used}, witness {w}", flush=True)
        print(f"{name}: {total} (efx, door set) single-piece cases, {surv} survive", flush=True)


if __name__ == "__main__":
    run()
