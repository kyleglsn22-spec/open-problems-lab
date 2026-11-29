"""Search for bad single-omission list assignments for total colouring. Version 1.

Lists are L(x) = {0..P-1} minus {w(x)} (one omitted colour per element). G has no total colouring from L
iff w meets every proper total P-colouring col (col(x) = w(x) for some x). CEGAR: the outer SAT solver picks
w, the inner one looks for a colouring avoiding w; each colouring found is added to the outer solver together
with `aug` random colour permutations of it (a permuted proper colouring is still proper), which prunes far
more than the plain clause.
"""
import itertools, random, time, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pysat.solvers import Cadical153
from blocks import total_conflicts


def search(V, E, P, aug=64, seed=0, time_limit=600, verbose=True, fix=None):
    """Returns ('bad', w) | ('none', iters) | ('timeout', iters). fix: dict element->colour forced in w."""
    rng = random.Random(seed)
    X = [('v', v) for v in V] + [('e', i) for i in range(len(E))]
    idx = {x: i for i, x in enumerate(X)}
    n = len(X)
    C = total_conflicts(V, E)
    o = lambda i, c: 1 + i * P + c
    y = lambda i, c: 1 + n * P + i * P + c
    outer, inner = Cadical153(), Cadical153()
    for i in range(n):
        outer.add_clause([o(i, c) for c in range(P)])
        for a, b in itertools.combinations(range(P), 2):
            outer.add_clause([-o(i, a), -o(i, b)])
        inner.add_clause([y(i, c) for c in range(P)])
        for a, b in itertools.combinations(range(P), 2):
            inner.add_clause([-y(i, a), -y(i, b)])
    for a, b in C:
        for c in range(P):
            inner.add_clause([-y(idx[a], c), -y(idx[b], c)])
    if fix:
        for x, c in fix.items():
            outer.add_clause([o(idx[x], c)])
    else:
        outer.add_clause([o(0, 0)])  # colour symmetry
    t0 = time.time(); it = 0
    while True:
        it += 1
        if time.time() - t0 > time_limit:
            return ('timeout', it)
        if not outer.solve():
            return ('none', it)
        m = outer.get_model()
        w = [next(c for c in range(P) if m[o(i, c) - 1] > 0) for i in range(n)]
        if not inner.solve(assumptions=[-y(i, w[i]) for i in range(n)]):
            return ('bad', {X[i]: w[i] for i in range(n)})
        mi = inner.get_model()
        col = [next(c for c in range(P) if mi[y(i, c) - 1] > 0) for i in range(n)]
        outer.add_clause([o(i, col[i]) for i in range(n)])
        for _ in range(aug):
            p = list(range(P)); rng.shuffle(p)
            outer.add_clause([o(i, p[col[i]]) for i in range(n)])
        if verbose and it % 2000 == 0:
            print(f'  ... {it} iterations {time.time()-t0:.0f}s', flush=True)


def noel():
    V, E = [], []
    for i in range(4):
        V += [(i, 'a'), (i, 'b')] + [(i, j) for j in range(4) if j != i]
        for j in range(4):
            if j != i:
                E += [((i, 'a'), (i, j), 0), ((i, 'b'), (i, j), 0)]
    for i, j in itertools.combinations(range(4), 2):
        E.append(((i, j), (j, i), 0))
    return V, E


if __name__ == '__main__':
    V, E = noel()
    t = time.time(); r = search(V, E, 5, verbose=True)
    print('Noel P=5:', r[0], f'{time.time()-t:.1f}s')
