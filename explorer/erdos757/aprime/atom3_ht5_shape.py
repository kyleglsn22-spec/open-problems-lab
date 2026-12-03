"""ATOM3.md section 13: shape data for the HT5 configurations of the near-tight catalogue, and checks of Lemma T3 and
Lemma MERGE3 (Erdős #757, EDGE3 star, s(H) = 0, hub degree 1).

For every HT5 configuration (x1, x2, x3; p, q) in the Q8-free slack-1 classes of the catalogue (as atom3_ht5_sparse.py):
  mu  = the largest number of x's in one minimum transversal of M;
  G3  = is there a transversal of M of size tau + 1 that meets {p, q} and holds all three x's;
  e2  = number of pairs of x's that share an edge;  d = degrees of the x's;  xpq = co-edged pairs (x_i, p or q);
  F0  = points of M' = M - {x1, x2, x3} in no minimum transversal of M'.
Lemma T3 check (mu = 2): every triple inside F0 with no co-edged pair lies in a tight set of M', or M' + triple has F7/Q8.
Lemma MERGE3 check (e2 <= 1, mu = 2, no G3): build W (x's merged into z inside B, a shared edge x_i x_j a replaced by
{y, z, a}); report tau(W) - tau(M) (the lemma says >= 0) and why W is not in Q.
usage: python3 atom3_ht5_shape.py ../tight/results/near_tight_classes.log.gz   (about 10 min)"""
import gzip, itertools, collections, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import H, has_f7, has_q8
if len(sys.argv) < 2: sys.exit(__doc__)
comb = itertools.combinations


def load(path):
    for l in gzip.open(path, 'rt'):
        if not l.startswith('CLASS'): continue
        a = l.replace('(', '').replace(')', '').replace(',', '').split()
        n, m, t = map(int, a[1:4])
        yield n, m, t, a[6], [tuple(map(int, x.split('.'))) for x in a if x.count('.') == 2]


def bits(c): return sum(1 << u for u in c)


def min_trans(masks, pts):
    for k in range(len(pts) + 1):
        out = [b for c in comb(pts, k) for b in [bits(c)] if all(b & mm for mm in masks)]
        if out: return k, out


def tight_has(masks, pts, f):
    fm = bits(f); rest = [u for u in pts if u not in f]
    for r in range(len(rest) + 1):
        for c in comb(rest, r):
            S = fm | bits(c)
            if sum(1 for mm in masks if mm & S == mm) >= bin(S).count('1') - 2: return True
    return False


def web(n, edges):
    """returns (H or None, reason): adds edges one at a time with the linear and sparse tests."""
    h = H(n)
    for f in edges:
        f = tuple(sorted(f))
        if not h.linear_ok(f): return None, 'not linear'
        if not h.sparse_ok(f): return None, 'not sparse'
        h.add(f)
    if has_f7(h): return None, 'F7'
    if has_q8(h): return None, 'Q8'
    return h, 'in Q'


stat = collections.Counter()
for n, m, t, q8, E in load(sys.argv[1]):
    if 3 * n + m - 9 * t != 1 or q8 != '-': continue
    masks = [bits(e) for e in E]; Es = [set(e) for e in E]
    T = [b for c in comb(range(n), t) for b in [bits(c)] if all(b & mm for mm in masks)]
    coed = lambda a, b: any(a in e and b in e for e in Es)
    deg = [sum(u in e for e in Es) for u in range(n)]
    for p, q in comb(range(n), 2):
        if coed(p, q): continue
        good = [S for S in T if S >> p & 1 or S >> q & 1]
        cand = [u for u in range(n) if u not in (p, q) and any(S >> u & 1 for S in good)]
        for xs in comb(cand, 3):
            if set(xs) in Es: continue
            xm = bits(xs)
            if any(bin(S & xm).count('1') >= 2 for S in good): continue
            mu = max(bin(S & xm).count('1') for S in T)
            e2 = sum(coed(a, b) for a, b in comb(xs, 2))
            d = tuple(sorted(deg[x] for x in xs)); xpq = sum(coed(x, r) for x in xs for r in (p, q))
            m2 = [mm for mm in masks if not mm & xm]; pts = [u for u in range(n) if u not in xs]
            g3 = any((b >> p & 1 or b >> q & 1) and all(b & mm for mm in m2) for c in comb(pts, t - 2) for b in [bits(c)])
            k, T0 = min_trans(m2, pts); assert k == t - mu
            used = 0
            for S in T0: used |= S
            F0 = [u for u in pts if not used >> u & 1]
            stat[('shape', n, 'mu', mu, 'G3', g3, 'e2', e2, 'd', d, 'xpq', xpq, '|F0|', len(F0))] += 1
            if mu == 2:
                E2 = [e for e in E if not set(e) & set(xs)]
                for f in comb(F0, 3):
                    if any(coed(a, b) and not any({a, b} <= e and set(xs) & e for e in Es) for a, b in comb(f, 2)):
                        stat[('T3', n, 'triple has a co-edged pair')] += 1; continue
                    if tight_has(m2, pts, f): stat[('T3', n, 'triple in a tight set of M-prime')] += 1; continue
                    stat[('T3', n, 'triple in no tight set: M-prime + triple is', web(n, E2 + [f])[1])] += 1
            if e2 <= 1 and mu == 2 and not g3:
                y, z = n, n + 1; new = [(y, p, q)]
                for e in E:
                    r = tuple(set(e) - set(xs))
                    if len(r) == 2: new.append((z,) + r)
                    if len(r) == 1: new.append((y, z) + r)
                W = [e for e in E if not set(e) & set(xs)] + new
                tw = min_trans([bits(e) for e in W], pts + [y, z])[0]
                stat[('MERGE3', n, 'tau(W) - tau(M)', tw - t, 'W is', web(n + 2, W)[1])] += 1
for k in sorted(stat, key=str): print(*k, ':', stat[k])
