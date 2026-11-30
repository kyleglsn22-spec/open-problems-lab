"""Job (a) data, idea-seat requests R1 and R2 (on-call 26), on the nine 14-point blocks (slack 0) and the leafless
slack-1 Q8-free classes of the near-tight log.

R1: degree-2 graph statistics. Degree-2 points, two adjacent if they share an edge. Component sizes, and the
    number of degree-2 points per edge.
R2: Lemma D2 test. For every edge vab with v, a of degree 2: v's other edge vcd, a's other edge axy, and every
    triple g in {c,d,x,y} meeting both pairs. H' = H - {v, a} + g (b keeps its other edges). Is H' in Q? Which
    conditions block it: linearity, sparsity, F7, Q8. What is s(H') - s(H)?
usage: python3 joba_d2.py
"""
import collections, gzip, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha
NT = os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')


def classes(target_slack):
    seen = set()
    for line in gzip.open(NT, 'rt'):
        if not line.startswith('CLASS'): continue
        head, rest = line.split(')', 1); n, m, t = map(int, head.split('(')[1].split(','))
        if 3 * n + m - 9 * t != target_slack: continue
        E = tuple(sorted(tuple(map(int, x.split('.'))) for x in rest.split() if x.count('.') == 2 and x[0].isdigit()))
        if (n, E) in seen: continue
        seen.add((n, E)); h = H(n)
        for e in E: h.add(e)
        d = collections.Counter(v for e in E for v in e)
        if has_q8(h) or min(d[v] for v in range(n)) < 2: continue
        yield n, E


def slack(n, E): return 3 * n + len(E) - 9 * (n - alpha(n, E))


def sparse_ok(n, E):
    for r in range(3, n + 1):
        pass
    from ortools.sat.python import cp_model
    md = cp_model.CpModel(); y = [md.NewBoolVar('') for _ in range(n)]; z = [md.NewBoolVar('') for _ in E]
    for i, e in enumerate(E):
        for v in e: md.AddImplication(z[i], y[v])
    md.Add(sum(z) >= 1); md.Maximize(sum(z) - sum(y))
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = 60; s.Solve(md)
    return s.ObjectiveValue() <= -2


def run(label, target):
    percls = collections.Counter(); r1 = collections.Counter(); r2 = collections.Counter(); ds = collections.Counter(); ncl = 0
    for n, E in classes(target):
        ncl += 1; d = collections.Counter(v for e in E for v in e); s0 = 3 * n + len(E) - 9 * (n - alpha(n, E))
        two = [v for v in range(n) if d[v] == 2]; got = False; anypair = False
        # R1
        par = {v: v for v in two}
        def f(x):
            while par[x] != x: x = par[x]
            return x
        for e in E:
            t = [v for v in e if d[v] == 2]
            for u, w in itertools.combinations(t, 2): par[f(u)] = f(w)
        comp = collections.Counter(f(v) for v in two)
        r1[('deg-2 points', len(two))] += 1
        r1[('component sizes', tuple(sorted(comp.values(), reverse=True)))] += 1
        r1[('deg-2 points per edge', tuple(sorted(sum(1 for v in e if d[v] == 2) for e in E)))] += 0  # too varied; skip
        # R2
        for e in E:
            for v, a in itertools.permutations(e, 2):
                if v > a or d[v] != 2 or d[a] != 2: continue
                anypair = True
                b = [x for x in e if x not in (v, a)][0]
                ev = [f_ for f_ in E if v in f_ and f_ != e][0]; ea = [f_ for f_ in E if a in f_ and f_ != e][0]
                cd = [x for x in ev if x != v]; xy = [x for x in ea if x != a]
                pool = sorted(set(cd) | set(xy))
                for g in itertools.combinations(pool, 3):
                    if not (set(g) & set(cd) and set(g) & set(xy)): continue
                    keep = [x for x in range(n) if x not in (v, a)]; idx = {x: i for i, x in enumerate(keep)}
                    E2 = [tuple(sorted(idx[x] for x in f_)) for f_ in E if v not in f_ and a not in f_]
                    g2 = tuple(sorted(idx[x] for x in g))
                    lin = not any(len(set(g2) & set(f_)) >= 2 for f_ in E2)
                    E2 = E2 + [g2]; n2 = n - 2
                    r2['tests'] += 1
                    if not lin: r2['blocked: linearity'] += 1; continue
                    hh = H(n2)
                    for f_ in E2: hh.add(f_)
                    sp, f7, q8 = sparse_ok(n2, E2), has_f7(hh), has_q8(hh)
                    key = 'in Q' if sp and not f7 and not q8 else 'blocked: ' + '+'.join(k for k, bad in (('sparsity', not sp), ('F7', f7), ('Q8', q8)) if bad)
                    r2[key] += 1; got = got or key == 'in Q'
                    ds[(key == 'in Q', slack(n2, E2) - s0)] += 1
        percls[(anypair, got)] += 1
    pass
    print(f"== {label}: {ncl} classes")
    print('  R2 classes by (has adjacent degree-2 pair, some H\' in Q):', sorted(percls.items()))
    for k, c in sorted(r1.items(), key=lambda kv: str(kv[0])):
        if c: print("  R1", k, c)
    print("  R2", dict(r2))
    print("  R2 s(H') - s(H) by (in Q, delta):", sorted(ds.items()))


if __name__ == "__main__":
    run('blocks (slack 0, Q8-free, leafless)', 0)
if __name__ == "__main__":
    run('leafless slack-1 Q8-free', 1)
