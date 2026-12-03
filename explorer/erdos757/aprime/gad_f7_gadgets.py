"""GAD slack 4, Corollary G7: least-slack gadgets whose disjoint-couple joins are all blocked.

Same gadget class as conjb_gadgets.py (regime (I) profile, linear, F7-free, Q8-free, SP). For each gadget, form
the join on each disjoint couple of pairs (new point w with edges w+P_i, w+P_j) and classify it: in Q, or blocked
by sparsity, F7 through w, Q8 through w. Report, per shape, the least slack of gadgets where (a) some join is
F7/Q8-blocked, and (b) every disjoint-couple join is blocked (the situation left open by Corollary G7).
usage: python3 gad_f7_gadgets.py NMAX
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8
from conjb_gadgets import profile, ok_sparse, TARGET
NMAX = int(sys.argv[1])
SHAPES = {'N6 disjoint': [(0, 1), (2, 3), (4, 5)], 'N5 two share': [(0, 1), (0, 2), (3, 4)]}


def sparse(n, E):
    for r in range(3, n + 1):
        for S in itertools.combinations(range(n), r):
            Ss = set(S)
            if sum(1 for f in E if set(f) <= Ss) > r - 2: return False
    return True


def join_status(n, E, Pi, Pj):
    w = n; J = E + [(w,) + tuple(Pi), (w,) + tuple(Pj)]
    if not sparse(n + 1, J): return 'sparsity'
    h = H(n + 1)
    for e in J: h.add(e)
    if has_f7(h): return 'F7'
    if has_q8(h): return 'Q8'
    return 'Q'


def main():
    for name, P in SHAPES.items():
        couples = [(p, q) for p, q in itertools.combinations(P, 2) if not set(p) & set(q)]
        N = max(max(p) for p in P) + 1
        best_a = best_b = None; ex_a = []; ex_b = []; stats = {}
        pairset = {frozenset(p) for p in P}
        for n in range(N, NMAX + 1):
            triples = [t for t in itertools.combinations(range(n), 3)
                       if not any(frozenset(q) in pairset for q in itertools.combinations(t, 2))]
            def dfs(i, E, used):
                nonlocal best_a, best_b, ex_a, ex_b
                if E:
                    tau, prof = profile(n, E, P)
                    if all(v == TARGET[r] for (r, U), v in prof.items()):
                        h = H(n)
                        for e in E: h.add(e)
                        if not has_f7(h) and not has_q8(h) and ok_sparse(n, E, P):
                            s = 3 * n + len(E) - 9 * tau
                            st = tuple(join_status(n, E, p, q) for p, q in couples)
                            stats[st] = stats.get(st, 0) + 1
                            if any(x in ('F7', 'Q8') for x in st):
                                if best_a is None or s < best_a: best_a, ex_a = s, []
                                if s == best_a and len(ex_a) < 3: ex_a.append((n, tuple(E), st))
                            if all(x != 'Q' for x in st):
                                if best_b is None or s < best_b: best_b, ex_b = s, []
                                if s == best_b and len(ex_b) < 3: ex_b.append((n, tuple(E), st))
                if len(E) >= n - 2: return
                for j in range(i, len(triples)):
                    t = triples[j]; pr = [frozenset(q) for q in itertools.combinations(t, 2)]
                    if any(q in used for q in pr): continue
                    dfs(j + 1, E + [t], used | set(pr))
            dfs(0, [], frozenset())
        print(f"{name}: couples {couples}")
        print(f"  join-status counts (gadgets, with repetition over labellings): {stats}")
        print(f"  (a) least slack with some join F7/Q8-blocked: {best_a}, examples {ex_a}")
        print(f"  (b) least slack with every couple join blocked: {best_b}, examples {ex_b}")


if __name__ == "__main__":
    main()
