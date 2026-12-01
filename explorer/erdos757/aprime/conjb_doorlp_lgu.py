"""LG+U relaxation for the single-piece survivors of conjb_doorlp.py (idea seat, on-call 43 follow-up).

Gadget: links V of the piece, leaves z_i (i in V), u extra new points U, and a linear sparse 3-graph Gamma on
leaves + U (every point of U in some Gamma-edge). Then R_V + Gamma has tau gain
    g = min over transversals X of Gamma of |X| + c(V - (X n leaves)),
and its slack is s + 4|V| + 3u + e(Gamma) - 9g >= 0 (>= 1 if a new point has degree 1), with the 3 / 6 / 7 bounds for
1 / 2 / 3+ forced new points (a new point is forced when it is in no optimal X).

Gamma is used only if no copy of F7 or Q8 through a new point can exist for ANY R and ANY choice of the pairs
(potential_copy). (Sparsity of R_V + Gamma follows from sparsity of Gamma and of
H+ as in DOORS.md §6; Theorem 10's bound 7 is used only when R_V + Gamma has fewer points than L.) 
Method: lazy constraints. Solve, read the c-profile, scan all (V, Gamma) numerically, add the violated ones, repeat.
usage: python3 conjb_doorlp_lgu.py u
"""
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conjb_doorlp as M
import conjb_caseA_anneal as A  # has_f7_q8
from ortools.sat.python import cp_model

_cache = {}
F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]


def potential_copy(nl, nu, G):
    """Is there a copy K of F7 or Q8 in R_V + Gamma, for SOME choice of R and of the pairs P_i, that uses a new
    point? K-edges with 3 new points must be Gamma-edges; with exactly 1 new point, that point is a leaf and the edge
    is its pendant edge (one per leaf, its other two points form P_leaf); with 0 new points they are R-edges. Pairs of
    distinct leaves must differ, and no R-edge may contain a pair (linearity of L). Anything else is allowed."""
    Gs = set(frozenset(e) for e in G); N = nl + nu
    for conf, k in ((F7, 7), (Q8, 8)):
        inc = [[e for e in conf if v in e] for v in range(k)]
        asg = [None] * k  # new point index, or -1 for an anonymous R point

        def edge_ok(e):
            vals = [asg[v] for v in e]
            if None in vals: return True
            new = [x for x in vals if x >= 0]
            if len(new) == 3: return frozenset(new) in Gs
            if len(new) == 2: return False
            if len(new) == 1: return new[0] < nl
            return True

        def final_ok():
            if all(x == -1 for x in asg): return False
            pend = {}
            for e in conf:
                vals = [asg[v] for v in e]; new = [x for x in vals if x >= 0]
                if len(new) == 1:
                    if new[0] in pend: return False
                    pend[new[0]] = frozenset(v for v in e if asg[v] == -1)
            pairs = list(pend.values())
            if len(set(pairs)) < len(pairs): return False
            for e in conf:
                if all(asg[v] == -1 for v in e):
                    if any(p <= set(e) for p in pairs): return False
            return True

        def bt(i, usedn):
            if i == k: return final_ok()
            for x in [-1] + [y for y in range(N) if y not in usedn]:
                asg[i] = x
                if all(edge_ok(e) for e in inc[i]):
                    if bt(i + 1, usedn | ({x} if x >= 0 else set())): asg[i] = None; return True
                asg[i] = None
            return False
        if bt(0, frozenset()): return True
    return False


def gammas(nl, nu):
    """Linear sparse Gamma on points 0..nl-1 (leaves) and nl..nl+nu-1 (U); returns (edges, minimal transversals)."""
    if (nl, nu) in _cache: return _cache[nl, nu]
    pts = list(range(nl + nu)); T = list(itertools.combinations(pts, 3)); out = []

    def ok(G):
        for a, b in itertools.combinations(G, 2):
            if len(set(a) & set(b)) > 1: return False
        P = sorted(set(x for e in G for x in e))
        for r in range(4, len(P) + 1):
            for S in itertools.combinations(P, r):
                if sum(1 for f in G if set(f) <= set(S)) > r - 2: return False
        return True

    def dfs(i, G):
        if G and all(any(u in e for e in G) for u in range(nl, nl + nu)) and not potential_copy(nl, nu, G):
            out.append(tuple(G))
        for j in range(i, len(T)):
            H = G + [T[j]]
            if ok(H): dfs(j + 1, H)
    dfs(0, [])
    res = []
    for G in out:
        ems = [sum(1 << v for v in e) for e in G]
        trans = [X for X in range(1 << (nl + nu)) if all(X & e for e in ems)]
        mins = [X for X in trans if not any(Y != X and Y & X == Y for Y in trans)]
        deg = [sum(1 for e in G if v in e) for v in pts]
        res.append((G, mins, deg))
    _cache[nl, nu] = res
    return res


def evaluate(cost, mins, nl, u, deg, s, G):
    g = min(cost(X) for X in mins)
    forced = sum(1 for v in range(nl + u) if min(cost(X | (1 << v)) for X in mins) >= g + 1)
    need = 1 if (any(deg[i] == 0 for i in range(nl)) or any(deg[i] == 1 for i in range(nl, nl + u))) else 0
    # Theorem 10 (>= 3 forced => >= 7) needs F3 below L, so only when R_V + Gamma has fewer points than L = R + P,
    # i.e. nl + u <= 6. Lemmas 8, 9, 14 need T* only, which holds up to |L| + 2 points.
    need = max(need, {0: 0, 1: 3, 2: 6}.get(forced, 7 if nl + u <= 6 else 6))
    return s + 4 * nl + 3 * u + len(G) - 9 * g, need


def check(cprof, s, L, nu):
    """Violated (V, u, Gamma) for a c-profile (dict over sorted tuples of links)."""
    cuts = []
    for r in range(1, len(L) + 1):
        for V in itertools.combinations(L, r):
            nl = len(V)
            for u in range(1, nu + 1):
                for G, mins, deg in gammas(nl, u):
                    def cost(X):
                        return bin(X).count("1") + cprof[tuple(V[i] for i in range(nl) if not X >> i & 1)]
                    w, need = evaluate(cost, mins, nl, u, deg, s, G)
                    if w < need: cuts.append((V, u, G, mins, deg))
    return cuts


def solve(used, parts, a, s, nu, max_iter=300):
    cuts = []

    def extra(m, S, C, j, L, B):
        for V, u, G, mins, deg in cuts:
            nl = len(V)

            def gain(must=None):
                opts = []
                for X in mins:
                    if must is not None: X = X | (1 << must)
                    rest = tuple(V[i] for i in range(nl) if not X >> i & 1)
                    opts.append(bin(X).count("1") + C[j, rest])
                v = m.NewIntVar(0, nl + u, ""); m.AddMinEquality(v, opts); return v
            g = gain()
            sv = S[j] + 4 * nl + 3 * u + len(G) - 9 * g
            low = any(deg[i] == 0 for i in range(nl)) or any(deg[i] == 1 for i in range(nl, nl + u))
            m.Add(sv >= (1 if low else 0))
            fl = []
            for v in range(nl + u):
                gv = gain(v); f = m.NewBoolVar("")
                m.Add(gv >= g + 1).OnlyEnforceIf(f); m.Add(gv <= g).OnlyEnforceIf(f.Not()); fl.append(f)
            for thr, lo in ((1, 3), (2, 6), (3, 7 if nl + u <= 6 else 6)):
                h = m.NewBoolVar(""); m.Add(sum(fl) >= thr).OnlyEnforceIf(h); m.Add(sum(fl) < thr).OnlyEnforceIf(h.Not())
                m.Add(sv >= lo).OnlyEnforceIf(h)

    for it in range(max_iter):
        w = M.feasible(used, parts, a, {0: s}, tripod=True, lg=True, full=True, extra=extra)
        if w is None: return ("DIES", it, len(cuts))
        if w == "UNKNOWN": return ("UNKNOWN", it, len(cuts))
        cprof = {U: v for (j, U), v in w["c"].items()}
        new = check(cprof, s, parts[0], nu)
        if not new: return ("SURVIVES", it, len(cuts), cprof)
        cuts.extend(new[:400])
    return ("ITER-LIMIT", max_iter, len(cuts))


if __name__ == "__main__":
    nu = int(sys.argv[1])
    F7_T5 = [(1, 2, 3, 4, 5), (1, 3, 4, 5, 6)]
    CASES = [("F7", u, [3, 12]) for u in F7_T5] + [("F7", (1, 2, 3, 4, 5, 6), [1, 2, 10, 11, 19, 20]),
                                                ("Q8", (0, 1, 2, 3, 4, 7), [7, 16])]
    for name, used, svals in CASES:
        E, n, W = (M.F7, 7, 26) if name == "F7" else (M.Q8, 8, 30)
        a = {D: W - 9 * M.tau_with(n, E, D) for D in M.subsets(used)}
        for s in svals:
            r = solve(used, [list(used)], a, s, nu)
            print(name, used, "s =", s, "->", r[0], f"(iterations {r[1]}, cuts {r[2]})", flush=True)
