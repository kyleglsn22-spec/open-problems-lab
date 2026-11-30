"""Job (a): local replacements with STRUCTURAL gain (idea-seat on-call 28, item 4).

Move: U (1 <= |U| <= UMAX, connected, containing a point of degree >= 3); delete U and the e(U) edges meeting it; add
k <= 2 linear triples inside N(U). Structural delta = max over inclusion-minimal X in N(U) meeting every new edge of the
least number of points of U covering the edges at U that X misses. Then tau(H) <= tau(H'') + delta for every H, and
structural gain = 3|U| + e(U) - k - 9 delta. Lists moves with structural gain >= 0 by local shape
(|U|, degrees in U, e(U), k, stub-overlap pattern), with whether H'' is in Q and the blockers.
usage: python3 joba_r3s.py UMAX [which]   which = five | all  (five = the 5 classes with no unblocked D2 move)
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
UMAX = int(sys.argv[1]); WHICH = sys.argv[2] if len(sys.argv) > 2 else 'five'
from aprime_core import H, has_q8, has_f7
from joba_d2 import classes, sparse_ok
from joba_r3 import CLASSES


def min_cover(edges, U):
    for r in range(0, len(U) + 1):
        for C in itertools.combinations(U, r):
            if all(set(e) & set(C) for e in edges): return r
    return 99


def minimal_hitting(add, pool):
    if not add: return [()]
    out = []
    for r in range(1, len(add) + 1):
        for X in itertools.combinations(pool, r):
            if all(set(t) & set(X) for t in add) and not any(set(Y) <= set(X) for Y in out): out.append(X)
    return out


def blockers(n, E):
    for e in E:
        if any(len(set(e) & set(f)) >= 2 for f in E if f != e): return 'linearity'
    h = H(n)
    for e in E: h.add(e)
    sp, f7, q8 = sparse_ok(n, E), has_f7(h), has_q8(h)
    b = '+'.join(k for k, bad in (('sparsity', not sp), ('F7', f7), ('Q8', q8)) if bad)
    return b or 'in Q'


def moves(n, E):
    d = collections.Counter(v for e in E for v in e)
    nb = {v: {x for e in E if v in e for x in e} - {v} for v in range(n)}
    for r in range(1, UMAX + 1):
        for U in itertools.combinations(range(n), r):
            if max(d[v] for v in U) < 3: continue
            comp = {U[0]}
            for _ in range(r): comp |= {u for u in U if nb[u] & comp}
            if comp != set(U): continue
            atU = [e for e in E if set(e) & set(U)]; eU = len(atU)
            N = sorted(set().union(*(nb[u] for u in U)) - set(U))
            rest = [e for e in E if not set(e) & set(U)]
            stubcount = collections.Counter(x for e in atU for x in e if x not in U)
            cands = [t for t in itertools.combinations(N, 3) if not any(len(set(t) & set(f)) >= 2 for f in rest)]
            for k in (0, 1, 2):
                for add in itertools.combinations(cands, k):
                    if k == 2 and len(set(add[0]) & set(add[1])) >= 2: continue
                    delta = max(min_cover([e for e in atU if not set(e) & set(X)], U)
                                for X in minimal_hitting(add, N))
                    gain = 3 * r + eU - k - 9 * delta
                    if gain < 0: continue
                    shape = (r, tuple(sorted(d[v] for v in U)), eU, k, tuple(sorted(stubcount.values(), reverse=True)),
                             tuple(sorted(stubcount[x] for t in add for x in t)))
                    keep = [x for x in range(n) if x not in U]; idx = {x: i for i, x in enumerate(keep)}
                    E3 = [tuple(sorted(idx[x] for x in f)) for f in rest + list(add)]
                    yield shape, gain, blockers(len(keep), E3), (U, add)


def run(label, cls):
    tally = collections.Counter(); ex = {}; percls = collections.Counter()
    for n, E in cls:
        got = False
        for shape, gain, bl, w in moves(n, E):
            tally[(shape, gain, bl)] += 1; ex.setdefault((shape, gain, bl), (n, w)); got = got or bl == 'in Q'
        percls[got] += 1
    print(f"== {label}: classes with an unblocked structural gain >= 0 move: {dict(percls)}")
    for k_, c in sorted(tally.items(), key=lambda kv: (kv[0][2] != 'in Q', -kv[1])):
        print("   shape (|U|, degU, e(U), k, stub multiplicities, new-edge point multiplicities), gain, status:", k_, c, "e.g.", ex[k_])


if WHICH == 'five':
    run('five classes with no unblocked D2 move', CLASSES)
else:
    run('blocks', list(classes(0)))
    run('leafless slack-1', list(classes(1)))
