"""Job (a) data, idea-seat on-call 27 requests Q1-Q3, on the same classes as joba_d2.py.

For every D2 move (edge vab with v, a of degree 2, other edges vcd and axy, triple g in {c,d,x,y} meeting both pairs):
Q1  shared shape (c = x) with H' in Q: is b adjacent to c in H (common edge), and what is d_H'(b) + d_H'(c)?
Q2  disjoint shape with H' in Q: with t = tau(H'), which of the constraints  B = "contains b", CD = "meets {c,d}",
    XY = "meets {x,y}"  can a transversal of H' - g of size t satisfy together (each pair, and all three)?
Q3  classes with no unblocked move, with the blockers of each of their moves.
usage: python3 joba_d2_shapes.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha, indep_at_least
from joba_d2 import classes, sparse_ok


def can(n, E, t, b, cd, xy, which):
    """Is there a transversal of size <= t of E (on n points) meeting the chosen constraints?"""
    extra = []
    if 'B' in which: extra.append((b,))
    if 'CD' in which: extra.append(tuple(cd))
    if 'XY' in which: extra.append(tuple(xy))
    return indep_at_least(n, list(E) + extra, n - t)


def run(label, target):
    q1 = collections.Counter(); q2 = collections.Counter(); q3 = []; tri_classes = 0; ncl = 0
    for n, E in classes(target):
        ncl += 1; d = collections.Counter(v for e in E for v in e); good = False; blockers = []; has_tri = False
        adjH = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
        for e in E:
            for v, a in itertools.permutations(e, 2):
                if v > a or d[v] != 2 or d[a] != 2: continue
                b = [x for x in e if x not in (v, a)][0]
                ev = [f for f in E if v in f and f != e][0]; ea = [f for f in E if a in f and f != e][0]
                cd = [x for x in ev if x != v]; xy = [x for x in ea if x != a]
                shared = set(cd) & set(xy); has_tri = has_tri or bool(shared)
                for g in itertools.combinations(sorted(set(cd) | set(xy)), 3):
                    if not (set(g) & set(cd) and set(g) & set(xy)): continue
                    keep = [x for x in range(n) if x not in (v, a)]; idx = {x: i for i, x in enumerate(keep)}
                    E2 = [tuple(sorted(idx[x] for x in f)) for f in E if v not in f and a not in f]
                    g2 = tuple(sorted(idx[x] for x in g)); n2 = n - 2
                    if any(len(set(g2) & set(f)) >= 2 for f in E2): blockers.append('linearity'); continue
                    E3 = E2 + [g2]; hh = H(n2)
                    for f in E3: hh.add(f)
                    sp, f7, q8 = sparse_ok(n2, E3), has_f7(hh), has_q8(hh)
                    if not (sp and not f7 and not q8):
                        blockers.append('+'.join(k for k, bad in (('sparsity', not sp), ('F7', f7), ('Q8', q8)) if bad)); continue
                    good = True
                    d2 = collections.Counter(x for f in E3 for x in f)
                    if shared:
                        c = shared.pop()
                        q1[(frozenset((b, c)) in adjH, d2[idx[b]] + d2[idx[c]])] += 1
                    else:
                        t = n2 - alpha(n2, E3); B, CD, XY = idx[b], [idx[x] for x in cd], [idx[x] for x in xy]
                        res = tuple(w for w in (('B', 'CD'), ('B', 'XY'), ('CD', 'XY'), ('B', 'CD', 'XY'))
                                    if can(n2, E2, t, B, CD, XY, w))
                        q2[res] += 1
        tri_classes += has_tri
        if not good: q3.append((n, E, collections.Counter(blockers)))
    print(f"== {label}: {ncl} classes, {tri_classes} with a shared-shape (triangle) move")
    print("  Q1 shared, H' in Q: (b ~ c in H, d_H'(b) + d_H'(c)) ->", sorted(q1.items()))
    print("  Q2 disjoint, H' in Q: achievable constraint combinations ->", sorted(q2.items(), key=lambda kv: -kv[1]))
    for x in q3: print("  Q3 no unblocked move:", x)


run('blocks (slack 0, Q8-free, leafless)', 0)
run('leafless slack-1 Q8-free', 1)
