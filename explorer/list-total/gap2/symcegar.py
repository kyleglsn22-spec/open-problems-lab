"""Exhaustive search for bad *symmetric* single-omission list assignments. Version 1.

Lists L(x) = palette - {w(x)}.  The graph has a symmetry pi (a permutation of vertices, hence of elements) and
the omission function is required to satisfy w(pi(x)) = sigma(w(x)) for a colour permutation sigma.  Then only
one w-value per element orbit is free.  CEGAR: the outer SAT solver picks the orbit values, the inner solver
looks for a total colouring avoiding w; each colouring found (plus `aug` random colour permutations of it,
which are also proper colourings) must be met by w.  Outer UNSAT = no symmetric bad assignment exists.
"""
import itertools, random, time, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Cadical153
from blocks import total_conflicts


def orbits(X, pimap):
    """pimap: dict element -> element. Returns rep[x] = (r, k) with x = pi^k(r)."""
    rep = {}
    for x in X:
        if x in rep: continue
        y, k = x, 0
        while y not in rep:
            rep[y] = (x, k); y = pimap[y]; k += 1
    return rep


def search(V, E, P, pi_v, sigma, aug=32, seed=0, time_limit=600, fixed=None, verbose=False):
    rng = random.Random(seed)
    X = [('v', v) for v in V] + [('e', i) for i in range(len(E))]
    eidx = {}
    for i, (u, w, t) in enumerate(E): eidx.setdefault((frozenset((u, w)), t), []).append(i)
    pimap = {}
    for x in X:
        if x[0] == 'v': pimap[x] = ('v', pi_v[x[1]])
        else:
            u, w, t = E[x[1]]
            cand = eidx[(frozenset((pi_v[u], pi_v[w])), t)]
            assert len(cand) == 1, 'parallel edges need distinct tags'
            pimap[x] = ('e', cand[0])
    rep = orbits(X, pimap)
    reps = sorted(set(r for r, _ in rep.values()), key=X.index)
    ri = {r: i for i, r in enumerate(reps)}
    sig = [list(range(P))]
    for _ in range(len(X)):
        sig.append([sigma[c] for c in sig[-1]])
    inv = lambda k, c: next(d for d in range(P) if sig[k][d] == c)  # sigma^{-k}
    # consistency: orbit length L must have sigma^L fix every value used
    n = len(X); xi = {x: i for i, x in enumerate(X)}
    o = lambda r, c: 1 + ri[r] * P + c
    base = 1 + len(reps) * P
    y = lambda i, c: base + i * P + c
    outer, inner = Cadical153(), Cadical153()
    olen = {}
    for x in X:
        r, k = rep[x]; olen[r] = max(olen.get(r, 0), k + 1)
    for r in reps:
        L = olen[r]
        allowed = [c for c in range(P) if sig[L][c] == c]
        outer.add_clause([o(r, c) for c in allowed])
        for c in range(P):
            if c not in allowed: outer.add_clause([-o(r, c)])
        for a, b in itertools.combinations(range(P), 2): outer.add_clause([-o(r, a), -o(r, b)])
    if fixed:
        for r, c in fixed.items(): outer.add_clause([o(r, c)])
    for i in range(n):
        inner.add_clause([y(i, c) for c in range(P)])
        for a, b in itertools.combinations(range(P), 2): inner.add_clause([-y(i, a), -y(i, b)])
    for a, b in total_conflicts(V, E):
        for c in range(P): inner.add_clause([-y(xi[a], c), -y(xi[b], c)])
    t0 = time.time(); it = 0
    while True:
        it += 1
        if time.time() - t0 > time_limit: return ('timeout', it, None)
        if not outer.solve(): return ('none', it, None)
        m = outer.get_model()
        wr = {r: next(c for c in range(P) if m[o(r, c) - 1] > 0) for r in reps}
        w = [sig[rep[x][1]][wr[rep[x][0]]] for x in X]
        if not inner.solve(assumptions=[-y(i, w[i]) for i in range(n)]):
            return ('bad', it, {X[i]: w[i] for i in range(n)})
        mi = inner.get_model()
        col = [next(c for c in range(P) if mi[y(i, c) - 1] > 0) for i in range(n)]
        for a in range(aug + 1):
            if a == 0: p = list(range(P))
            else: p = list(range(P)); rng.shuffle(p)
            outer.add_clause([o(rep[X[i]][0], inv(rep[X[i]][1], p[col[i]])) for i in range(n)])
        if verbose and it % 1000 == 0: print(f'  ... {it} it {time.time()-t0:.0f}s', flush=True)


def ltc2(D):
    """LTC-2 graph: blocks b = 0..D, privates ('p',a) a < D-1, terminals t = j (towards block j != b)."""
    V, E = [], []
    for b in range(D + 1):
        V += [(b, ('p', a)) for a in range(D - 1)] + [(b, j) for j in range(D + 1) if j != b]
        for a in range(D - 1):
            for j in range(D + 1):
                if j != b: E.append(((b, ('p', a)), (b, j), 0))
    for i, j in itertools.combinations(range(D + 1), 2):
        E.append(((i, j), (j, i), 0))
    m = D + 1
    pi = {}
    for (b, t) in V:
        pi[(b, t)] = ((b + 1) % m, t if isinstance(t, tuple) else (t + 1) % m)
    return V, E, pi


if __name__ == '__main__':
    V, E, pi = ltc2(3)
    sigma = [1, 2, 3, 0, 4]  # Z_4 on colours 0..3, colour 4 fixed
    t = time.time(); r = search(V, E, 5, pi, sigma, verbose=True)
    print('Noel graph, Z4-symmetric, P=5:', r[0], r[1], f'{time.time()-t:.1f}s')
