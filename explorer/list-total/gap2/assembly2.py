"""Assembly CEGAR without enumerating block states. Version 1.

Blocks have fixed lists; only the cross-edge lists (exactly k colours from `palette`) are searched.
Inner: SAT on the whole graph with the cross lists passed as assumptions. Each colouring found gives the
outer clause "some cross edge t t' (whose end vertices got different colours) has its list inside
U_t | U_t'", where U_t is the set of colours on t and its block edges in that colouring. Exact: the set of
cross lists for which the whole graph is not colourable is exactly what the outer solver converges to.
"""
import itertools, time
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from blocks import total_conflicts


def assemble_full(blocks, cross, palette, k, time_limit=600, verbose=False, extra_outer=None, hint=None, pool_in=None, pool_out=None):
    """blocks: list of (V, E, L, terms) with L: element -> colour set. Vertices are renamed (b, v).
    cross: list of ((b, t_index), (b2, t_index2)). Returns ('bad', lists) | ('none', it) | ('timeout', it)."""
    pool = IDPool()
    GV, GE, GL = [], [], {}
    term_of = {}
    inc_block = {}
    for b, (V, E, L, terms) in enumerate(blocks):
        for v in V:
            GV.append((b, v)); GL[('v', (b, v))] = set(L[('v', v)])
        for i, (u, w, tag) in enumerate(E):
            GL[('e', len(GE))] = set(L[('e', i)]); GE.append(((b, u), (b, w), tag))
        for ti, t in enumerate(terms):
            term_of[b, ti] = (b, t)
    nblockE = len(GE)
    for e, (x, y) in enumerate(cross):
        GL[('e', len(GE))] = set(palette); GE.append((term_of[x], term_of[y], 'x'))
    X = [('v', v) for v in GV] + [('e', i) for i in range(len(GE))]
    y = {}
    inner = Cadical153()
    for x in X:
        cs = sorted(GL[x])
        for c in cs: y[x, c] = pool.id(('y', x, c))
        inner.add_clause([y[x, c] for c in cs])
        for a, b2 in itertools.combinations(cs, 2): inner.add_clause([-y[x, a], -y[x, b2]])
    for a, b2 in total_conflicts(GV, GE):
        for c in GL[a] & GL[b2]: inner.add_clause([-y[a, c], -y[b2, c]])
    inc = {}
    for i in range(nblockE):
        for v in GE[i][:2]: inc.setdefault(v, []).append(i)
    outer = Cadical153(); lvar = {}
    for e in range(len(cross)):
        lits = [pool.id(('l', e, z)) for z in palette]
        for z, l in zip(palette, lits): lvar[e, z] = l
        ke = k[e] if isinstance(k, (list, tuple)) else k
        outer.append_formula(CardEnc.equals(lits, ke, vpool=pool, encoding=EncType.seqcounter).clauses)
    if extra_outer:
        for cl in extra_outer(lvar): outer.add_clause(cl)
    def learn(used_list, tag):
        cl = []
        for e, used in enumerate(used_list):
            if used is None: continue
            aux = pool.id(('aux', tag, e))
            for z in palette:
                if z not in used: outer.add_clause([-aux, -lvar[e, z]])
            cl.append(aux)
        outer.add_clause(cl)
    if pool_in:
        for j, (colb, used_list) in enumerate(pool_in):
            if all(c in GL[x] for x, c in colb.items()):
                learn(used_list, ('p', j))
    t0 = time.time(); it = 0
    while True:
        it += 1
        if time.time() - t0 > time_limit: return ('timeout', it)
        if it == 1 and hint is not None:
            lists = {e: list(hint[e]) for e in range(len(cross))}
        else:
            if not outer.solve(): return ('none', it)
            m = set(l for l in outer.get_model() if l > 0)
            lists = {e: [z for z in palette if lvar[e, z] in m] for e in range(len(cross))}
        assum = [-y[('e', nblockE + e), z] for e in range(len(cross)) for z in palette if z not in lists[e]]
        if not inner.solve(assumptions=assum): return ('bad', lists)
        mi = set(l for l in inner.get_model() if l > 0)
        col = {x: c for (x, c), v in y.items() if v in mi}
        def U(tv):
            return {col[('v', tv)]} | {col[('e', i)] for i in inc.get(tv, [])}
        used_list = []
        for e, (a, b2) in enumerate(cross):
            ta, tb = term_of[a], term_of[b2]
            used_list.append(None if col[('v', ta)] == col[('v', tb)] else frozenset(U(ta) | U(tb)))
        learn(used_list, it)
        if pool_out is not None:
            colb = {x: c for x, c in col.items() if not (x[0] == 'e' and x[1] >= nblockE)}
            pool_out.append((colb, used_list))
        if verbose and it % 500 == 0: print(f'   assembly ... {it} it {time.time()-t0:.0f}s', flush=True)
