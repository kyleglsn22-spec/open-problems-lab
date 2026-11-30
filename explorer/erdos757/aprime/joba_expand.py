"""Job (a), reverse of Q5: D2 expansions of the slack-1 classes up to NMAX points.

Parent M (connected, Q8-free, slack 1). Expansion at an edge g of M: H = M - g + new points v, a + edges vab, vcd,
axy, where {c,d} and {x,y} each meet g, g is inside {c,d,x,y}, and b is any other point of M. Keep H if it is linear
and leafless. Does tau rise (s(H) = 0)? Every tau-rise case is checked for membership in Q and for being a 14-point
block (12 edges, minimum degree 2). In the other cases: is there a minimum transversal of M through b that meets
{x,y} (or {c,d}) and covers M - g (the "witness")?
usage: python3 joba_expand.py NMAX classes.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7, alpha, indep_at_least
from joba_d2 import sparse_ok
NMAX = int(sys.argv[1]); cl = pickle.load(open(sys.argv[2], 'rb'))
st = collections.Counter(); rises = []
for n, E in cl:
    if n > NMAX: continue
    a0 = alpha(n, E); t0 = n - a0
    if 3 * n + len(E) - 9 * t0 != 1: continue
    st['parents'] += 1
    for g in E:
        rest = [e for e in E if e != g]
        splits = set()
        for c in g:  # shared shape: pairs {c,d}, {c,y} with {c,d,y} = g
            d_, y_ = [x for x in g if x != c]
            splits.add((frozenset((c, d_)), frozenset((c, y_))))
        for xx in g:  # disjoint: {c,d} = g - xx, {xx, y} with y outside g
            for y in range(n):
                if y not in g: splits.add((frozenset(set(g) - {xx}), frozenset((xx, y))))
        for P, Qp in splits:
            for b in range(n):
                if b in P or b in Qp: continue
                v, a = n, n + 1
                E2 = rest + [tuple(sorted((v, a, b))), tuple(sorted((v,) + tuple(P))), tuple(sorted((a,) + tuple(Qp)))]
                if any(len(set(e) & set(f)) >= 2 for e, f in itertools.combinations(E2, 2)): continue
                deg = collections.Counter(x for e in E2 for x in e)
                if min(deg[x] for x in range(n + 2)) < 2: continue
                st['expansions (linear, leafless)'] += 1
                t = n + 2 - alpha(n + 2, E2)
                if t == t0 + 1:
                    hh = H(n + 2)
                    for e in E2: hh.add(e)
                    inq = sparse_ok(n + 2, E2) and not has_f7(hh) and not has_q8(hh)
                    st['tau rises'] += 1; st['tau rises, in Q'] += inq
                    if inq: st['tau rises, in Q, is a 14-point block'] += (n + 2 == 14 and len(E2) == 12)
                else:
                    # witness: transversal of M - g of size t0 containing b and meeting both pairs
                    w = indep_at_least(n, rest + [(b,), tuple(P), tuple(Qp)], n - t0)
                    st['no rise'] += 1; st['no rise, witness through b meeting both pairs'] += w
print(dict(st))
