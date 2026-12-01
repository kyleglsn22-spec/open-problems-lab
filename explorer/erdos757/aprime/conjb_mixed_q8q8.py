"""Door accounting for the 9-point Q8+Q8 double core (DOORS.md section 12).

K = {035, 046, 078, 138, 145, 167, 236, 257}, efx = 035, is the circuit of H+ (8 edges, 9 points), and holds three
Q8 copies through efx, missing the points 4, 8, 2 respectively. The six points 0, 1, 3, 5, 6, 7 lie in every
obstruction, so by Lemma V and Lemma K2 they have degree <= 3 = their K-degree: no outside edge. The doors 2, 4, 8 have
K-degree 2 and no common K-edge. Outside edges meet K in a door (one-door link: door + pair outside) or in two doors
(two-door link {a, b, y}; at most one per pair of doors, by linearity).
Caps (Lemma V2: every obstruction contains a or b for any two doors a, b, so H+ - {a, b} is in Q and
s(H+ - {a, b}) = -2 - 6 - e({a, b}) + 9j >= 0 with j <= 2): deg(a) + deg(b) <= 10, or 11 if a, b share an edge.
The whole outside is treated as ONE (possibly disconnected) piece R: (c), (V) with the 3 / 6 / 7 bounds for forced doors,
(P), (FP) remain valid for a disconnected R. Exact formula: for every door set D, a(D) + s + t - 9 c(U_D) <= -2,
with a(D) = 4*8 + 3 - 9 tau_K(D), t the number of links, U_D the links meeting no door of D; and some D attains -2.
usage: python3 conjb_mixed_q8q8.py
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from ortools.sat.python import cp_model
from conjb_doorlp import tau_with, subsets

K = [(0, 3, 5), (0, 4, 6), (0, 7, 8), (1, 3, 8), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
DOORS = (2, 4, 8)
a = {D: 35 - 9 * tau_with(9, K, D) for D in subsets(DOORS)}


def feasible(links):
    """links: list of tuples of doors (length 1 or 2)."""
    t = len(links); L = tuple(range(t)); m = cp_model.CpModel()
    s = m.NewIntVar(0, 300, "s"); C = {U: m.NewIntVar(0, len(U), "") for U in subsets(L)}
    two = [len(links[i]) == 2 for i in L]
    m.Add(C[()] == 0)
    for U in subsets(L):
        for i in L:
            if i in U: continue
            V = tuple(sorted(U + (i,))); m.Add(C[V] >= C[U]); m.Add(C[V] <= C[U] + 1)
    z = m.NewBoolVar(""); m.Add(s == 0).OnlyEnforceIf(z); m.Add(s >= 1).OnlyEnforceIf(z.Not())
    for U in subsets(L):
        if 1 <= len(U) <= 2: m.Add(C[U] == 0).OnlyEnforceIf(z)
    for V in subsets(L):
        if not V: continue
        sv = s + sum(7 if two[i] else 4 for i in V) - 9 * C[V]
        m.Add(sv >= 1)
        # forced points of R + V: a door d of V lies in no minimum transversal iff c(V - L_d) = c(V), where L_d is the
        # set of links of V at d (a cover through d costs tau(R) + 1 + c(V - L_d)). One point per door, however many
        # links it carries.
        fs = []
        for d in sorted(set(x for i in V for x in links[i])):
            W = tuple(i for i in V if d not in links[i])
            b = m.NewBoolVar(""); m.Add(C[W] == C[V]).OnlyEnforceIf(b); m.Add(C[W] != C[V]).OnlyEnforceIf(b.Not())
            fs.append(b)
        for thr, low in ((1, 3), (2, 6), (3, 7)):
            g = m.NewBoolVar(""); m.Add(sum(fs) >= thr).OnlyEnforceIf(g); m.Add(sum(fs) < thr).OnlyEnforceIf(g.Not())
            m.Add(sv >= low).OnlyEnforceIf(g)
    fp = []
    for i in L:
        b = m.NewBoolVar(""); m.Add(C[(i,)] >= 1).OnlyEnforceIf(b); m.Add(C[(i,)] == 0).OnlyEnforceIf(b.Not())
        if two[i]: m.Add(s >= 3).OnlyEnforceIf(b)
        else: fp.append(b)
    for thr, low in ((1, 6), (2, 7)):
        g = m.NewBoolVar(""); m.Add(sum(fp) >= thr).OnlyEnforceIf(g); m.Add(sum(fp) < thr).OnlyEnforceIf(g.Not())
        m.Add(s >= low).OnlyEnforceIf(g)
    hits = []
    for D in subsets(DOORS):
        U = tuple(i for i in L if not set(links[i]) & set(D))
        m.Add(a[D] + s + t - 9 * C[U] <= -2)
        b = m.NewBoolVar(""); m.Add(a[D] + s + t - 9 * C[U] == -2).OnlyEnforceIf(b); hits.append(b)
    m.AddBoolOr(hits)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = 60
    r = sol.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE): return {"s": sol.Value(s), "c(all)": sol.Value(C[L])}
    return None if r == cp_model.INFEASIBLE else "UNKNOWN"


def main():
    pairs = list(itertools.combinations(DOORS, 2)); total = surv = 0
    for tw in itertools.product((0, 1), repeat=3):
        for ms in itertools.product(range(9), repeat=3):
            deg = {d: 2 + ms[k] + sum(tw[j] for j, p in enumerate(pairs) if d in p) for k, d in enumerate(DOORS)}
            if any(deg[x] + deg[y] > 10 + tw[j] for j, (x, y) in enumerate(pairs)): continue
            links = [(d,) for k, d in enumerate(DOORS) for _ in range(ms[k])] + [p for j, p in enumerate(pairs) if tw[j]]
            if not links: continue
            total += 1
            w = feasible(links)
            if w is not None:
                surv += 1; print("SURVIVES", "one-door counts", dict(zip(DOORS, ms)), "two-door", [p for j, p in enumerate(pairs) if tw[j]], w, flush=True)
    print(f"{total} link configurations, {surv} survive", flush=True)


if __name__ == "__main__":
    main()
