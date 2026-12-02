"""CONJB single-copy survivors (DOORS.md sections 5-11) with POINT DELETIONS added (notes 757-46, data).

Setting as in conjb_doorlp_sub.py (one F7/Q8 copy F on P, one-door links at the doors in `used`, one outside piece,
sub-webs of L, X forced in L, s(H+) = -2 exactly). In this single-copy case (K1) holds (the copy is the only
obstruction), so for every nonempty U <= P, H+ - U lies in H+ - v for some v in P and is in Q with fewer
points. With the exact drop
    j = g - g_U,  g = min over D <= used of tau_F(D) + c(used - D),
                  g_U = min over D <= used - U of tau_{F - U}(D) + c(used - U - D),
we get s(H+ - U) = -2 - 3|U| - e(U) + 9j >= 0, e(U) = (F-edges meeting U) + (links at doors of U), and >= 3 / 6 / 7
when 1 / 2 / 3 points of P - U are forced in H+ - U (7 needs H+ - U smaller than L: always, since |U| >= 1).
A witness printed as UNKNOWN is a solver timeout, counted as a survivor.
usage: python3 conjb_doorlp_del.py [K]   (deletions of at most K points, default 2; about 11 min)
"""
import itertools, sys
from conjb_doorlp import F7, Q8, tau_with, subsets, feasible
from conjb_doorlp_sub import make_extra

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2


def del_extra(n, E, used):
    def extra(m, S, C, j, L, Bj):
        links = tuple(sorted(L))
        def cv(U): return C[j, tuple(sorted(U))]
        def gmin(EE, avail, must=None):
            opts = []
            for D in subsets(avail):
                DD = tuple(sorted(set(D) | ({must} if must is not None else set())))
                opts.append(tau_with(n, EE, DD) if EE else len(DD))
                opts[-1] = opts[-1] + cv([i for i in avail if i not in DD])
            v = m.NewIntVar(0, 40, ""); m.AddMinEquality(v, opts); return v
        g = gmin(E, links)
        for r in range(1, KMAX + 1):
            for U in itertools.combinations(range(n), r):
                EU = [e for e in E if not set(e) & set(U)]
                avail = tuple(i for i in links if i not in U)
                gU = gmin(EU, avail)
                eU = len(E) - len(EU) + sum(1 for i in links if i in U)
                sv = S[j] - S[j] - 2 - 3 * r - eU + 9 * (g - gU)
                m.Add(sv >= 0)
                fl = []
                for p in range(n):
                    if p in U or not any(p in e for e in EU): continue
                    gp = gmin(EU, avail, must=p)
                    b = m.NewBoolVar(""); m.Add(gp >= gU + 1).OnlyEnforceIf(b); m.Add(gp <= gU).OnlyEnforceIf(b.Not()); fl.append(b)
                for thr, low in ((1, 3), (2, 6), (3, 7)):
                    h = m.NewBoolVar(""); m.Add(sum(fl) >= thr).OnlyEnforceIf(h); m.Add(sum(fl) < thr).OnlyEnforceIf(h.Not())
                    m.Add(sv >= low).OnlyEnforceIf(h)
    return extra


def run():
    print("deletions of at most", KMAX, "points, on top of conjb_doorlp_sub.py (tripod, LG, sub-webs, X, EQ)", flush=True)
    for name, E, n, W, special, tmin in [("F7", F7, 7, 26, [0], 5), ("Q8", Q8, 8, 30, [5, 6], 6)]:
        doors_all = [v for v in range(n) if v not in special]
        a = {D: W - 9 * tau_with(n, E, D) for D in subsets(tuple(doors_all))}
        total = surv = 0
        for efx in E:
            for t in range(tmin, len(doors_all) + 1):
                for used in itertools.combinations(doors_all, t):
                    au = {D: a[D] for D in subsets(used)}
                    ex = make_extra(n, E, efx, used); dx = del_extra(n, E, used)
                    def extra2(m, S, C, j, L, Bj, ex=ex, dx=dx, au=au, used=used):
                        ex(m, S, C, j, L, Bj); dx(m, S, C, j, L, Bj)
                        hits = []
                        for D in subsets(used):
                            U = tuple(i for i in used if i not in D)
                            b = m.NewBoolVar(""); m.Add(au[D] + S[j] + len(L) - 9 * C[j, U] == -2).OnlyEnforceIf(b)
                            hits.append(b)
                        m.AddBoolOr(hits)
                    total += 1
                    w = feasible(used, [list(used)], au, tripod=True, lg=True, extra=extra2)
                    if w is not None:
                        surv += 1
                        print(f"{name} SURVIVES: efx {efx}, doors {used}, witness {w}", flush=True)
        print(f"{name}: {total} (efx, door set) single-piece cases, {surv} survive", flush=True)


if __name__ == "__main__":
    run()
