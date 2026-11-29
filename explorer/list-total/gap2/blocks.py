"""Block abstraction for list total colouring (gap-2 search). Version 1.

A *block* is a multigraph B with some *terminal* vertices; each terminal gets one cross edge to another block.
For a list assignment on B, the *state* of terminal t in a total colouring is (c(t), U_t) where U_t is the set
of colours on t and its internal edges. A cross edge e = t t' (lists L(e)) is colourable iff
c(t) != c(t') and L(e) minus (U_t | U_t') is nonempty. Cross edges are pairwise disjoint (one per terminal),
so the whole graph is colourable iff some choice of one realizable state tuple per block satisfies every
cross edge. block_states() enumerates the realizable tuples with a SAT solver (projected enumeration).
"""
import itertools
from pysat.solvers import Cadical153
from pysat.formula import IDPool


def total_conflicts(V, E):
    """E: list of (u, w, tag) (tag distinguishes parallel edges). Elements: ('v',v), ('e',idx)."""
    out = []
    for i, (u, w, _) in enumerate(E):
        out.append((('v', u), ('v', w)))
        out.append((('v', u), ('e', i)))
        out.append((('v', w), ('e', i)))
    for i, j in itertools.combinations(range(len(E)), 2):
        if {E[i][0], E[i][1]} & {E[j][0], E[j][1]}:
            out.append((('e', i), ('e', j)))
    return list(set(out))


def build_solver(V, E, L, extra_clauses_fn=None):
    """L: dict element -> iterable of colours. Returns (solver, pool, y)."""
    pool = IDPool()
    X = [('v', v) for v in V] + [('e', i) for i in range(len(E))]
    y = {}
    s = Cadical153()
    for x in X:
        cs = sorted(L[x])
        for c in cs:
            y[x, c] = pool.id(('y', x, c))
        s.add_clause([y[x, c] for c in cs])
        for a, b in itertools.combinations(cs, 2):
            s.add_clause([-y[x, a], -y[x, b]])
    for a, b in total_conflicts(V, E):
        for c in set(L[a]) & set(L[b]):
            s.add_clause([-y[a, c], -y[b, c]])
    return s, pool, y, X


def colourable(V, E, L):
    s, pool, y, X = build_solver(V, E, L)
    ok = s.solve()
    model = None
    if ok:
        m = set(v for v in s.get_model() if v > 0)
        model = {x: c for (x, c), var in y.items() if var in m}
    s.delete()
    return ok, model


def block_states(V, E, L, terms, limit=10**6):
    """Set of tuples ((c(t), frozenset(U_t)) for t in terms) realizable by total colourings from L."""
    s, pool, y, X = build_solver(V, E, L)
    inc = {t: [i for i, (u, w, _) in enumerate(E) if t in (u, w)] for t in terms}
    proj = []  # projection variables
    pv = {}
    for t in terms:
        cols = set(L[('v', t)])
        for i in inc[t]:
            cols |= set(L[('e', i)])
        for c in sorted(cols):
            srcs = [y[('v', t), c]] if (('v', t), c) in y else []
            srcs += [y[('e', i), c] for i in inc[t] if (('e', i), c) in y]
            u = pool.id(('u', t, c))
            pv[t, c] = u
            s.add_clause([-u] + srcs)
            for v in srcs:
                s.add_clause([u, -v])
            proj.append(u)
        for c in sorted(L[('v', t)]):
            proj.append(y[('v', t), c])
    states = set()
    while s.solve():
        m = set(v for v in s.get_model() if v > 0)
        st = []
        for t in terms:
            ct = [c for c in L[('v', t)] if y[('v', t), c] in m][0]
            U = frozenset(c for (tt, c), u in pv.items() if tt == t and u in m)
            st.append((ct, U))
        states.add(tuple(st))
        s.add_clause([-v if v in m else v for v in proj])
        if len(states) >= limit:
            break
    s.delete()
    return states


def cross_ok(st1, st2, Le):
    (c1, U1), (c2, U2) = st1, st2
    return c1 != c2 and bool(set(Le) - U1 - U2)
