"""On-call 19 request 1: degree-free one-point extensions of the Q8-free classes of a near-tight cell (n,m,tau).

For every Q8-free class M in the cell and every choice of three disjoint pairs, each pair not inside an edge of M:
does tau rise when a new point r is joined to the three pairs (edges r+p)? tau rises iff every maximum independent
set of M contains one of the pairs. Survivors (tau rises) are classified: is M + r sparse, F7-free, Q8-free (in Q),
and the degrees of the six pair points in M. No degree restriction on M or on the pair points.
usage: python3 conjb_ext20.py 19,16,8
"""
import collections, gzip, os, sys
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha
from conjb_ext20_core import max_indep_sets
NT = os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')
cell = tuple(map(int, sys.argv[1].split(',')))


def classes():
    seen = set()
    for line in gzip.open(NT, 'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
        if (n, m, t) != cell: continue
        E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
        if (n, E) not in seen: seen.add((n, E)); yield n, E


def sparse(n, E):
    """e[S] <= |S| - 2 for every S spanned by >= 1 edge: check edge subsets via vertex subsets of the union."""
    from ortools.sat.python import cp_model
    md = cp_model.CpModel(); y = [md.NewBoolVar('') for _ in range(n)]; z = [md.NewBoolVar('') for _ in E]
    for i, e in enumerate(E):
        for v in e: md.AddImplication(z[i], y[v])
    md.Add(sum(z) >= 1); md.Maximize(sum(z) - sum(y))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 60; s.Solve(md)
    return s.ObjectiveValue() <= -2


st = collections.Counter(); surv = []
for n, E in classes():
    h = H(n)
    for e in E: h.add(e)
    if has_q8(h): st['Q8 classes skipped'] += 1; continue
    st['classes'] += 1
    a = alpha(n, E); I = max_indep_sets(n, E, a); full = (1 << len(I)) - 1
    adj = {frozenset(p) for e in E for p in combinations(e, 2)}
    deg = collections.Counter(v for e in E for v in e)
    pairs = [p for p in combinations(range(n), 2) if frozenset(p) not in adj]
    mask = {p: sum(1 << i for i, S in enumerate(I) if p[0] in S and p[1] in S) for p in pairs}
    pairs = [p for p in pairs if mask[p]]  # a pair in no maximum independent set never helps
    for i, p in enumerate(pairs):
        for j in range(i + 1, len(pairs)):
            q = pairs[j]
            if set(p) & set(q): continue
            mpq = mask[p] | mask[q]
            for k in range(j + 1, len(pairs)):
                r = pairs[k]
                if set(r) & (set(p) | set(q)): continue
                if mpq | mask[r] != full: continue
                st['tau rises'] += 1
                Z = list(E) + [p + (n,), q + (n,), r + (n,)]; hh = H(n + 1)
                for e in Z: hh.add(e)
                sp, f7, q8 = sparse(n + 1, Z), has_f7(hh), has_q8(hh); inQ = sp and not f7 and not q8
                st['tau rises, M+r in Q'] += inQ
                def inq(F):
                    hg = H(n + 1)
                    for e in F: hg.add(e)
                    return not has_f7(hg) and not has_q8(hg) and sparse(n + 1, F)
                gs = [g for g in Z if inq([e for e in Z if e != g])]
                st['tau rises, some Z - g in Q'] += bool(gs)
                if gs: print("Z - g IN Q", E, (p, q, r), gs)
                st['tau rises, blocker ' + '+'.join(k for k, b in (('sparsity', not sp), ('F7', f7), ('Q8', q8)) if b)] += 1
                surv.append((E, (p, q, r), inQ, tuple(sorted(deg[v] for v in p + q + r))))
print(dict(st))
print("pair-point degree patterns among tau-rises:", collections.Counter(x[3] for x in surv).most_common())
for x in surv[:5]: print("example", x)
