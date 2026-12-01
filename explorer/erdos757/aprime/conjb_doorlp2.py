"""CONJB Parts II/III with two-door links: integer feasibility of the door accounting (first pass, basic constraints).

Setting as in conjb_doorlp.py (H+ contains a copy of F7 or Q8 on P, the only obstruction, (K1), (K2) on P; the centre
of F7 and the twins of Q8 carry no outside edge, every other point of P at most one). New here: a link may have two
points in P (a two-door link {p, q, y}; {p, q} is then a pair of P not covered by the copy, since H+[P] is the copy
and H+ is linear). A link is covered by D'' when one of its doors is in D''. For piece j, c_j(U) is the least number
of extra points (over tau(R_j)) for a transversal of R_j that meets the outside pair of every one-door link in U and
contains the outside point y of every two-door link in U. Then
    s(H+) = max over D'' of [ a(D'') + sum_j ( s_j + k_j - 9 c_j(U_j) ) ],
and a counterexample has every term <= -2.

Constraints (all valid; the one-door ones are those of conjb_doorlp.py):
  (c)  c(empty) = 0, c(U) <= c(U + i) <= c(U) + 1.
  (V)  For V nonempty, R_V = R + a leaf edge z_i u_i v_i on the pair of each one-door link in V + a pendant edge
       y_i z_i z_i' at the outside point of each two-door link in V. R_V is in Q (leaves and pendant edges lie in no
       F7, Q8 or sparsity violation, and keep linearity), |R_V| <= |R| + 6 < |L|, and tau(R_V) = tau(R) + c(V)
       (swap a pendant point for y). So s + 4|V1| + 7|V2| - 9c(V) >= 1 (T*: a non-block component). A link i is
       forced in R_V when c(V - i) = c(V): its leaf (one-door), or both new pendant points (two-door), lie in no
       minimum transversal. Counting forced points f: f >= 1 gives >= 3, f >= 2 gives >= 6, f >= 3 gives >= 7
       (Lemma 8, Lemmas 9/14, Theorem 10 with F3 below L).
  (P)  c({i}) >= 1 for a one-door link: both pair points are forced in R (s >= 6; two such links: s >= 7).
       c({i}) >= 1 for a two-door link: y is forced in R (s >= 3, Lemma 8).
  (BR) A one-link piece: one-door link -> pendant edge, s = 6, c = 1; two-door link -> a single point, s = 3, c = 1.
  (FP) s_j = 0 means R_j is a disjoint union of blocks (T*). Any two points of one block lie in a common minimum
       transversal (README Fact P), and different blocks are independent, so c_j(U) = 0 for |U| <= 2.
usage: python3 conjb_doorlp2.py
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


def matchings(pairs):
    """All nonempty sets of pairwise disjoint pairs."""
    out = []
    def rec(i, cur, used):
        if cur: out.append(tuple(cur))
        for j in range(i, len(pairs)):
            p = pairs[j]
            if p[0] in used or p[1] in used: continue
            rec(j + 1, cur + [p], used | set(p))
    rec(0, [], set())
    return out


def feasible(links, parts, a, doors_of):
    """links: list of link ids; doors_of[i] = tuple of its doors (1 or 2); parts: partition of link ids."""
    m = cp_model.CpModel(); S = {}; C = {}
    two = {i: len(doors_of[i]) == 2 for i in links}
    for j, L in enumerate(parts):
        S[j] = m.NewIntVar(0, 200, f"s{j}")
        for U in subsets(tuple(L)): C[j, U] = m.NewIntVar(0, len(U), "")
        m.Add(C[j, ()] == 0)
        for U in subsets(tuple(L)):
            for i in L:
                if i in U: continue
                V = tuple(sorted(U + (i,)))
                m.Add(C[j, V] >= C[j, U]); m.Add(C[j, V] <= C[j, U] + 1)
        if len(L) == 1:
            m.Add(S[j] == (3 if two[L[0]] else 6)); m.Add(C[j, (L[0],)] == 1); continue
        z = m.NewBoolVar(""); m.Add(S[j] == 0).OnlyEnforceIf(z); m.Add(S[j] >= 1).OnlyEnforceIf(z.Not())
        for U in subsets(tuple(L)):
            if 1 <= len(U) <= 2: m.Add(C[j, U] == 0).OnlyEnforceIf(z)
        for V in subsets(tuple(L)):
            if not V: continue
            sv = S[j] + sum(7 if two[i] else 4 for i in V) - 9 * C[j, V]
            m.Add(sv >= 1)
            fpts = []
            for i in V:
                W = tuple(x for x in V if x != i)
                b = m.NewBoolVar(""); m.Add(C[j, W] == C[j, V]).OnlyEnforceIf(b); m.Add(C[j, W] != C[j, V]).OnlyEnforceIf(b.Not())
                fpts.append((2 if two[i] else 1) * b)
            f = sum(fpts)
            for thr, low in ((1, 3), (2, 6), (3, 7)):
                g = m.NewBoolVar(""); m.Add(f >= thr).OnlyEnforceIf(g); m.Add(f < thr).OnlyEnforceIf(g.Not())
                m.Add(sv >= low).OnlyEnforceIf(g)
        fp1 = []
        for i in L:
            b = m.NewBoolVar(""); m.Add(C[j, (i,)] >= 1).OnlyEnforceIf(b); m.Add(C[j, (i,)] == 0).OnlyEnforceIf(b.Not())
            if two[i]: m.Add(S[j] >= 3).OnlyEnforceIf(b)
            else: fp1.append(b)
        for thr, low in ((1, 6), (2, 7)):
            g = m.NewBoolVar(""); m.Add(sum(fp1) >= thr).OnlyEnforceIf(g); m.Add(sum(fp1) < thr).OnlyEnforceIf(g.Not())
            m.Add(S[j] >= low).OnlyEnforceIf(g)
    used = sorted(set(d for i in links for d in doors_of[i]))
    for D in subsets(tuple(used)):
        U = [i for i in links if not set(doors_of[i]) & set(D)]
        expr = [S[j] + len(L) - 9 * C[j, tuple(sorted(i for i in L if i in U))] for j, L in enumerate(parts)]
        m.Add(a[D] + sum(expr) <= -2)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = 60
    r = sol.Solve(m)
    if r in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return {f"s{j}": sol.Value(S[j]) for j in S} | {f"c{j}{U}": sol.Value(C[j, U]) for (j, U) in C if len(U) == 1}
    return None if r == cp_model.INFEASIBLE else "UNKNOWN"


def main():
    for name, E, n, W, special in [("F7", F7, 7, 26, [0]), ("Q8", Q8, 8, 30, [5, 6])]:
        ok = [v for v in range(n) if v not in special]
        covered = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
        free_pairs = [p for p in itertools.combinations(ok, 2) if frozenset(p) not in covered]
        a = {D: W - 9 * tau_with(n, E, D) for D in subsets(tuple(ok))}
        total = surv = unknown = 0
        for M in matchings(free_pairs):
            rest = [v for v in ok if v not in {x for p in M for x in p}]
            for ones in subsets(tuple(rest)):
                doors_of = {k: M[k] for k in range(len(M))}
                for d in ones: doors_of[len(doors_of)] = (d,)
                links = list(doors_of)
                for parts in partitions(links):
                    total += 1
                    w = feasible(links, parts, a, doors_of)
                    if w is None: continue
                    if w == "UNKNOWN": unknown += 1
                    else: surv += 1
                    print(f"{name} SURVIVES: links {[doors_of[i] for i in links]}, pieces "
                          f"{[[doors_of[i] for i in L] for L in parts]}, witness {w}", flush=True)
        print(f"{name}: {total} cases with at least one two-door link, {surv} survive, {unknown} unknown", flush=True)


if __name__ == "__main__":
    main()
