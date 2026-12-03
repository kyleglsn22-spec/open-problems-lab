"""CONJB Parts II/III (F7 and Q8 blockers, one-door links only): integer feasibility of the door accounting.

Setting (CONJB.md Parts II, III): H+ = L + efx contains a copy of F7 (or Q8) on P, every link edge has exactly one
point (its door) in P, at most one link per door. For a door set D'' the exact formula is
    s(H+) = max over D'' of [ a(D'') + sum_j beta_j(D'') ],  beta_j = s_j + k_j - 9 c_j(U_j),
where piece j has k_j links, slack s_j, and c_j(U) = least extra points (over tau(R_j)) for a transversal of R_j that
meets the outside pairs of the links in U; U_j = links of piece j whose doors are not in D''. A counterexample has
s(H+) = -2, so every D'' gives a(D'') + sum_j beta_j <= -2.

Valid constraints used (all proved in the notes):
  (c) c_j(empty) = 0 and c_j(U) <= c_j(U + i) <= c_j(U) + 1.
  (V) For V nonempty, R_V = R_j + a leaf edge on each pair of V is in Q, has tau(R_V) = tau(R_j) + c_j(V), so
      s(R_V) = s_j + 4|V| - 9 c_j(V) >= 1 (it has a non-block component, T*). The leaf z_i (i in V) is forced in R_V
      exactly when c_j(V - i) = c_j(V). With f forced leaves: s(R_V) >= 3 (f = 1), >= 6 (f = 2), >= 7 (f >= 3):
      Lemma 8, Lemmas 9/14, and Theorem 10 with F3 below L (disconnected cases give at least 9).
  (P) In R_j itself both points of P_i are forced when c_j({i}) >= 1: one such pair gives s_j >= 6, two give s_j >= 7.
  (BR) A one-link piece is a pendant edge (Lemma BR): s_j = 6 and c_j({i}) = 1.
Prints every (door set, partition) that survives, with one witness.
  (T) only with the argument "tripod": for links V (|V| >= 3) of one piece and a triple T in V, R + a leaf edge on
      each pair of V + the tripod edge on the leaves of T has tau gain g = min over leaf sets Z meeting T of
      |Z| + c(V - Z), and slack s_j + 4|V| + 1 - 9g >= 0 (>= 1 when |V| > 3, since a leaf is left). This needs
      the tripod graph in Q: H+ sparse (Lemma SP analogue), and T not a star whose outer points form an edge of R
      (Lemma T3). The solver may declare any family of triples "collinear stars" (exempt), subject only to: two exempt
      triples share at most one link.
  (LG) only with the argument "lg" (idea seat, on-call 41, Lemma LG): for links V of one piece and any nonempty
      linear, sparse 3-graph G of maximum degree <= 2 on the leaves of V, R_V + E(G) has tau gain
      g = min over leaf transversals Z of G of |Z| + c(V - Z), and slack s_j + 4|V| + e(G) - 9g >= 0 (>= 1 if some
      leaf is in no edge of G), unless some edge of G is an exempt triple. Forced leaves add the 3 / 6 / 7 bounds.
      Needs H+ sparse. (T) is the case of G a single edge.
usage: python3 conjb_doorlp.py [tripod | lg] [mixed]
"""
import itertools, sys
from ortools.sat.python import cp_model

F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]


def tau_with(n, E, D):
    for t in range(n + 1):
        for T in itertools.combinations(range(n), t):
            if set(D) <= set(T) and all(set(e) & set(T) for e in E): return t


def partitions(xs):
    if not xs: yield []; return
    first, rest = xs[0], xs[1:]
    for p in partitions(rest):
        for i in range(len(p)): yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def subsets(xs):
    for r in range(len(xs) + 1):
        yield from itertools.combinations(xs, r)


def leaf_graphs(V):
    """All nonempty 3-graphs G on the leaves of V that are linear, sparse (e_G[Z'] <= |Z'| - 2) and of max degree <= 2."""
    T = list(itertools.combinations(V, 3)); out = []
    def ok(G):
        d = {}
        for e in G:
            for v in e: d[v] = d.get(v, 0) + 1
        if max(d.values()) > 2: return False
        for a, b in itertools.combinations(G, 2):
            if len(set(a) & set(b)) > 1: return False
        pts = sorted(d)
        for r in range(3, len(pts) + 1):
            for S in itertools.combinations(pts, r):
                e = sum(1 for f in G if set(f) <= set(S))
                if e > r - 2: return False
        return True
    def dfs(i, G):
        if G: out.append(tuple(G))
        for j in range(i, len(T)):
            H = G + [T[j]]
            if ok(H): dfs(j + 1, H)
    dfs(0, [])
    return out


def feasible(used, parts, a, fix=None, tripod=False, lg=False, full=False, no_exempt=False, no_pair_forced=False,
             mixed=False, extra=None):
    """full: return every c value and the exempt triples. no_exempt: forbid exempt triples. no_pair_forced: c({i}) = 0.
    mixed: H+ is not assumed sparse; it has one sparsity circuit through P (on-call 43, MX1-MX3). An unknown set of
    at least 3 links is marked "circuit". A tripod or LG gadget on links V of one piece is used only when it is
    certainly sparse: not when every circuit link lies in some leaf set Z' with e_G[Z'] = |Z'| - 2 (MX2)."""
    m = cp_model.CpModel(); S = {}; C = {}; B = {}
    circ = {i: m.NewBoolVar(f"circ{i}") for i in used}
    if mixed: m.Add(sum(circ.values()) >= 3)
    else:
        for i in used: m.Add(circ[i] == 0)

    def csub(X):
        # true iff every circuit link lies in X (only meaningful when mixed)
        v = m.NewBoolVar("")
        if not mixed: m.Add(v == 0); return v
        out = [circ[i] for i in used if i not in X]
        m.AddBoolAnd([o.Not() for o in out]).OnlyEnforceIf(v)
        if out: m.AddBoolOr(out).OnlyEnforceIf(v.Not())
        else: m.Add(v == 1)
        return v
    for j, L in enumerate(parts):
        S[j] = m.NewIntVar(0, 200, f"s{j}")
        if fix and j in fix: m.Add(S[j] == fix[j])
        for U in subsets(tuple(L)):
            C[j, U] = m.NewIntVar(0, len(U), f"c{j}{U}")
        m.Add(C[j, ()] == 0)
        for U in subsets(tuple(L)):
            for i in L:
                if i in U: continue
                V = tuple(sorted(U + (i,)))
                m.Add(C[j, V] >= C[j, U]); m.Add(C[j, V] <= C[j, U] + 1)
        if len(L) == 1:
            m.Add(S[j] == 6); m.Add(C[j, (L[0],)] == 1); continue
        for V in subsets(tuple(L)):
            if not V: continue
            sv = S[j] + 4 * len(V) - 9 * C[j, V]
            m.Add(sv >= 1)
            forced = []
            for i in V:
                W = tuple(x for x in V if x != i)
                b = m.NewBoolVar(""); m.Add(C[j, W] == C[j, V]).OnlyEnforceIf(b); m.Add(C[j, W] != C[j, V]).OnlyEnforceIf(b.Not())
                forced.append(b)
            f = sum(forced)
            for thr, low in ((1, 3), (2, 6), (3, 7)):
                g = m.NewBoolVar(""); m.Add(f >= thr).OnlyEnforceIf(g); m.Add(f < thr).OnlyEnforceIf(g.Not())
                m.Add(sv >= low).OnlyEnforceIf(g)
        if tripod:
            # b[T] = 1 allows T to be a star whose outer points form an edge of R (then the tripod on T is F7).
            # Two such triples share at most one link: sharing two pairs forces the same centre, and two triples of
            # outer points sharing two points cannot both be edges (linearity).
            b = {T: m.NewBoolVar("") for T in itertools.combinations(L, 3)}
            B[j] = b
            if no_exempt:
                for T in b: m.Add(b[T] == 0)
            for T1, T2 in itertools.combinations(b, 2):
                if len(set(T1) & set(T2)) >= 2: m.Add(b[T1] + b[T2] <= 1)
            for V in subsets(tuple(L)):
                if len(V) < 3: continue
                if lg:
                    for G in leaf_graphs(V):
                        def gain(Zmust=None):
                            opts = []
                            for Z in subsets(V):
                                if Zmust is not None and Zmust not in Z: continue
                                if not all(set(e) & set(Z) for e in G): continue
                                rest = tuple(x for x in V if x not in Z)
                                opts.append(len(Z) + C[j, rest])
                            v = m.NewIntVar(0, len(V), ""); m.AddMinEquality(v, opts); return v
                        g = gain()
                        covered = set(x for e in G for x in e)
                        sv = S[j] + 4 * len(V) + len(G) - 9 * g
                        ok0 = m.NewBoolVar("")  # true when no edge of G is exempt
                        m.AddBoolAnd([b[e].Not() for e in G]).OnlyEnforceIf(ok0)
                        m.AddBoolOr([b[e] for e in G]).OnlyEnforceIf(ok0.Not())
                        # MX2: sparsity can fail only if all circuit links lie in a G-tight leaf set
                        tight = [Zp for Zp in subsets(V) if len(Zp) >= 3 and
                                 sum(1 for e in G if set(e) <= set(Zp)) == len(Zp) - 2]
                        fails = [csub(Zp) for Zp in tight]
                        ok = m.NewBoolVar("")
                        m.AddBoolAnd([ok0] + [f_.Not() for f_ in fails]).OnlyEnforceIf(ok)
                        m.AddBoolOr([ok0.Not()] + fails).OnlyEnforceIf(ok.Not())
                        m.Add(sv >= (0 if covered == set(V) else 1)).OnlyEnforceIf(ok)
                        fl = []
                        for z in V:
                            gz = gain(z)
                            f = m.NewBoolVar(""); m.Add(gz >= g + 1).OnlyEnforceIf(f); m.Add(gz <= g).OnlyEnforceIf(f.Not())
                            fl.append(f)
                        for thr, low in ((1, 3), (2, 6), (3, 7)):
                            hh = m.NewBoolVar(""); m.Add(sum(fl) >= thr).OnlyEnforceIf(hh); m.Add(sum(fl) < thr).OnlyEnforceIf(hh.Not())
                            both = m.NewBoolVar(""); m.AddBoolAnd([hh, ok]).OnlyEnforceIf(both); m.AddBoolOr([hh.Not(), ok.Not()]).OnlyEnforceIf(both.Not())
                            m.Add(sv >= low).OnlyEnforceIf(both)
                    continue
                for tri in itertools.combinations(V, 3):
                    # leaves on V, tripod edge on the leaves of tri: a cover uses a set Z of leaves meeting tri
                    g = m.NewIntVar(0, len(V), "")
                    opts = []
                    for Z in subsets(V):
                        if not set(Z) & set(tri): continue
                        rest = tuple(x for x in V if x not in Z)
                        opts.append(len(Z) + C[j, rest])
                    m.AddMinEquality(g, opts)
                    m.Add(S[j] + 4 * len(V) + 1 - 9 * g >= (0 if len(V) == 3 else 1)).OnlyEnforceIf(
                        [b[tri].Not(), csub(tri).Not()])
        if extra is not None: extra(m, S, C, j, L, B.get(j))
        if no_pair_forced:
            for i in L: m.Add(C[j, (i,)] == 0)
        fp = []
        for i in L:
            b = m.NewBoolVar(""); m.Add(C[j, (i,)] >= 1).OnlyEnforceIf(b); m.Add(C[j, (i,)] == 0).OnlyEnforceIf(b.Not()); fp.append(b)
        for thr, low in ((1, 6), (2, 7)):
            g = m.NewBoolVar(""); m.Add(sum(fp) >= thr).OnlyEnforceIf(g); m.Add(sum(fp) < thr).OnlyEnforceIf(g.Not())
            m.Add(S[j] >= low).OnlyEnforceIf(g)
    for D in subsets(used):
        U = set(used) - set(D)
        tot = a[D]
        expr = []
        for j, L in enumerate(parts):
            UJ = tuple(sorted(i for i in L if i in U))
            expr.append(S[j] + len(L) - 9 * C[j, UJ])
        m.Add(tot + sum(expr) <= -2)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = 60
    r = sol.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        w = {f"s{j}": sol.Value(S[j]) for j in S}
        if mixed: w["circuit links"] = [i for i in used if sol.Value(circ[i])]
        if full:
            w["c"] = {(j, U): sol.Value(C[j, U]) for (j, U) in C}
            w["exempt"] = {j: [T for T in B[j] if sol.Value(B[j][T])] for j in B}
            return w
        w.update({f"c{j}{U}": sol.Value(C[j, U]) for (j, U) in C if len(U) <= 2 and U})
        return w
    if r == cp_model.INFEASIBLE: return None
    return "UNKNOWN"


def main():
    tripod = len(sys.argv) > 1 and sys.argv[1] in ("tripod", "lg")
    lg = len(sys.argv) > 1 and sys.argv[1] == "lg"
    mixed = "mixed" in sys.argv[2:]
    print("tripod constraint:", tripod, "| leaf-graph constraint (LG):", lg, "| mixed case (circuit through P):", mixed)
    for name, E, n, W, special, tmin in [("F7", F7, 7, 26, [0], 4), ("Q8", Q8, 8, 30, [5, 6], 5)]:
        doors_all = [v for v in range(n) if v not in special]
        a = {}
        for D in subsets(tuple(doors_all)): a[D] = W - 9 * tau_with(n, E, D)
        total = surv = 0
        for t in range(tmin, len(doors_all) + 1):
            for used in itertools.combinations(doors_all, t):
                au = {D: a[D] for D in subsets(used)}
                for parts in partitions(list(used)):
                    total += 1
                    w = feasible(used, parts, au, tripod=tripod, lg=lg, mixed=mixed)
                    if w is not None:
                        surv += 1
                        print(f"{name} SURVIVES: doors {used}, pieces {parts}, witness {w}")
        print(f"{name}: {total} (door set, partition) cases with t >= {tmin}, {surv} survive")


if __name__ == "__main__":
    main()
