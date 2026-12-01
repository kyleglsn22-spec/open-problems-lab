"""GAD: which class conditions does the bound need? Least slack of regime-(I) gadgets (as in conjb_gadgets.py) with
some conditions dropped, shapes N = 6 and N = 5, on at most NMAX points (m <= n - 2 always, linear always).
Modes: full (SP + F7-free + Q8-free, = conjb_gadgets), sparse (plain sparsity, no SP, F7/Q8-free),
sp_noF (SP, F7 and Q8 allowed), none (linear only, m <= n - 2).
usage: python3 gad_relax.py NMAX
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
sys.argv = [sys.argv[0], sys.argv[1]]
import conjb_gadgets as G
from aprime_core import H, has_f7, has_q8
NMAX = int(sys.argv[1])


def plain_sparse(n, E):
    for r in range(3, n + 1):
        for S in itertools.combinations(range(n), r):
            Ss = set(S); e = sum(1 for f in E if set(f) <= Ss)
            if e > r - 2: return False
    return True


def ok(mode, n, E, P):
    h = H(n)
    for e in E: h.add(e)
    fq = not has_f7(h) and not has_q8(h)
    if mode == 'full': return fq and G.ok_sparse(n, E, P)
    if mode == 'sparse': return fq and plain_sparse(n, E)
    if mode == 'sp_noF': return G.ok_sparse(n, E, P)
    return True


def run(name, P, mode):
    N = max(max(p) for p in P) + 1; best = None; ex = []
    pairset = {frozenset(p) for p in P}
    for n in range(N, NMAX + 1):
        triples = [t for t in itertools.combinations(range(n), 3)
                   if not any(frozenset(q) in pairset for q in itertools.combinations(t, 2))]
        def dfs(i, E, used):
            nonlocal best, ex
            if E:
                tau, prof = G.profile(n, E, P)
                if all(v == G.TARGET[r] for (r, U), v in prof.items()):
                    s = 3 * n + len(E) - 9 * tau
                    if (best is None or s <= best) and ok(mode, n, E, P):
                        if best is None or s < best: best, ex = s, []
                        if len(ex) < 2: ex.append((n, tuple(E)))
            if len(E) >= n - 2: return
            for j in range(i, len(triples)):
                t = triples[j]; pr = [frozenset(q) for q in itertools.combinations(t, 2)]
                if any(q in used for q in pr): continue
                dfs(j + 1, E + [t], used | set(pr))
        dfs(0, [], frozenset())
    print(f"{name} [{mode}]: least slack {best}, examples {ex}", flush=True)


for name in ('N6 disjoint', 'N5 two share'):
    for mode in ('full', 'sparse', 'sp_noF', 'none'):
        run(name, G.SHAPES[name], mode)
