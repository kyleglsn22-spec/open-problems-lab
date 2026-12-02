"""Swap the other side for a small gadget (ATOM3B.md §7; bookkeeping over T*, data for the gadgets).

For a side statement (pattern, c, delta >= d) ==> s(X) >= v, let R' be a small web of Q (a connected class with at most
NMAX points, or G0 = a point plus an edge; at least 3 points, see below) with three crossing parts of the complementary sizes. If
X + R' (glued by the three crossing edges P_i u P'_i) is in Q and has fewer points than H, then T* gives
s(X + R') >= 1 (a block X + R' would have |X| = 14 - |R'| <= 11, where the census already gives s(X) >= v; this is why
a single point is not used as R'), and
s(X + R') = s(X) + s(R') + 3 - 9t with t = min_S c_X(S) + c_R'(S^c) >= the same min over the statement's c, so

    s(X) >= 9t - 2 - s(R')        whenever the other side of the cut has more than |R'| points.

Membership of X + R' in Q is checked from what is known about X only: X is linear, sparse and F7-free, its pair parts are
not co-edged, and delta_X >= d. The checker (valid) tests linearity, sparsity for every set of crossing edges, and
searches every way a copy of F7 (the 5-edge configuration) or Q8 could use a gadget point, the rest of the copy being
arbitrary X-edges subject to those facts; a gadget is used only when no such copy exists.

usage: python3 atom3b_swap.py CLASSES.pkl ENGINE.log    (CLASSES from make_classes_pkl.py NMAX; ENGINE.log from
atom3b_engine.py ... codel); prints the best valid swap bound for every statement and the count closed."""
import pickle, itertools, sys, re, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atom3_profiles import linear
ORDER = [frozenset(c) for r in range(1, 4) for c in itertools.combinations(range(3), r)]
F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]

def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]

def umin(n, E, need):
    """least |U| - e[U] over gadget point sets U containing need"""
    best = 99; rest = [v for v in range(n) if v not in need]
    for r in range(len(rest) + 1):
        for extra in itertools.combinations(rest, r):
            U = set(need) | set(extra)
            best = min(best, len(U) - sum(1 for e in E if set(e) <= U))
    return best

def sparse_ok(Xp, n, E, Rp, d):
    """X + R' sparse: a set meeting X in S_X and R' in U, with the crossing edges J inside, has
    (|S_X| - e[S_X]) + (|U| - e[U]) - |J| >= 2. For |J| < 3 we only use that X is sparse (a single point gives 1);
    for J = all three (or a J whose X-points are all crossing points) we use delta_X >= d."""
    allx = set(x for P in Xp for x in P)
    for r in range(1, 4):
        for J in itertools.combinations(range(3), r):
            xs = set(x for i in J for x in Xp[i]); rs = set(x for i in J for x in Rp[i])
            lbx = 1 if len(xs) == 1 else 2
            if xs == allx: lbx = max(lbx, d)
            if lbx + umin(n, E, rs) - r < 2: return False
    return True

def copy_exists(Xp, n, E, Rp, d, conf):
    """is there a copy of conf in X + R' through a gadget point, consistent with what is known about X?"""
    Rset = set(frozenset(e) for e in E)
    xcross = sorted(set(x for P in Xp for x in P))
    cross = [frozenset([('X', x) for x in Xp[i]] + [('R', x) for x in Rp[i]]) for i in range(3)]
    pairs = [frozenset(P) for P in Xp if len(P) == 2]
    npts = max(max(e) for e in conf) + 1
    edges_at = [[e for e in conf if max(e) == v] for v in range(npts)]
    img = []; found = []
    def edge_ok(e):
        pts = [img[v] for v in e]; kinds = set(p[0] for p in pts)
        if kinds == {'R'}: return frozenset(p[1] for p in pts) in Rset
        if kinds <= {'X', 'A'}:      # an X-edge: may not contain a pair part (pairs are not co-edged in X)
            xl = set(p[1] for p in pts if p[0] == 'X')
            return not any(P <= xl for P in pairs)
        return frozenset(pts) in cross   # mixed: must be a crossing edge (other X points are never on one)
    def xcheck():
        xe = [e for e in conf if all(img[v][0] in 'XA' for v in e)]
        if len(xe) == len(conf): return False          # whole copy inside X: X is F7- and Q8-free
        for r in range(1, len(xe) + 1):
            for F in itertools.combinations(xe, r):
                V = set(img[v] for e in F for v in e)
                if len(V) - r < 2: return False        # X sparse
                if len(V | set(('X', x) for x in xcross)) - r < d: return False   # delta_X >= d
        return True
    def rec(v, nanon):
        if found: return
        if v == npts:
            if any(p[0] == 'R' for p in img) and xcheck(): found.append(list(img))
            return
        used = set(img)
        for c in [('R', x) for x in range(n)] + [('X', x) for x in xcross] + [('A', a) for a in range(nanon + 1)]:
            if c in used: continue
            img.append(c)
            if all(edge_ok(e) for e in edges_at[v]): rec(v + 1, nanon + (1 if c == ('A', nanon) else 0))
            img.pop()
    rec(0, 0)
    return found[0] if found else None

def valid(Xp, n, E, Rp, d):
    if not linear(Xp, Rp): return False, 'linear'
    if not sparse_ok(Xp, n, E, Rp, d): return False, 'sparse'
    for name, conf in (('F7', F7), ('Q8', Q8)):
        f = copy_exists(Xp, n, E, Rp, d, conf)
        if f: return False, (name, f)
    return True, ''

def gadget_census(classes):
    items = []
    for n, E in classes:
        em = [sum(1 << v for v in e) for e in E]; k = 0
        while not trans(n, em, k): k += 1
        items.append((n, [tuple(e) for e in E], k))
    items.append((4, [(1, 2, 3)], 1))      # G0: the point 0 plus the edge 123 (each component must hold a crossing point)
    gad = collections.defaultdict(list)
    for n, E, k in items:
        s = 3 * n + len(E) - 9 * k
        em = [sum(1 << v for v in e) for e in E]
        fams = [trans(n, em, k + j) for j in range(4)]
        cov = {p for e in E for p in itertools.combinations(sorted(e), 2)}
        cands = [(v,) for v in range(n)] + [p for p in itertools.combinations(range(n), 2) if p not in cov]
        mask = {P: [sum(1 << i for i, T in enumerate(F) if any(T >> v & 1 for v in P)) for F in fams] for P in cands}
        best = [bin(b).count('1') - sum(1 for m in em if m & b == m) for b in range(1 << n)]
        for bit in range(n):
            for b in range(1 << n):
                if not b >> bit & 1 and best[b | 1 << bit] < best[b]: best[b] = best[b | 1 << bit]
        for tri in itertools.permutations(cands, 3):
            pts = set(x for P in tri for x in P)
            if n == 4 and E == [(1, 2, 3)] and (0 not in pts or not pts & {1, 2, 3}): continue
            cv = []
            for S in ORDER:
                for j in range(4):
                    m = -1
                    for i in S: m &= mask[tri[i]][j]
                    if m: break
                else: j = 4
                cv.append(j)
            d = min(best[sum(1 << v for v in pts)], 5)
            lab = {}; pat = tuple(tuple(lab.setdefault(v, len(lab)) for v in P) for P in tri)
            gad[(pat, tuple(cv), d)].append((s, n, E, tri))
    return gad

if __name__ == '__main__':
    gad = gadget_census(pickle.load(open(sys.argv[1], 'rb')))
    print('#', len(gad), 'gadget profiles', flush=True)
    rx = re.compile(r'^(CLOSED|open  ) \| engine bound (\d+) .*\| (\(\(.*\)\)\)) (\([\d, ]+\)) d>=(\d) ==> s >= (\d+) \[L=(\d+) census=(\w+)')
    tot = closed = new = 0
    for line in open(sys.argv[2]):
        m = rx.match(line.strip())
        if not m: continue
        status, eb = m.group(1), int(m.group(2))
        X = eval(m.group(3))[1]; cX = dict(zip(ORDER, eval(m.group(4)))); cX[frozenset()] = 0
        d, v, L = int(m.group(5)), int(m.group(6)), int(m.group(7))
        best = (-99, None)
        for (pat, cv, dR), lst in gad.items():
            if any(len(P) + len(Q) != 3 for P, Q in zip(X, pat)) or d + dR < 5 or not linear(X, pat): continue
            cR = dict(zip(ORDER, cv)); cR[frozenset()] = 0
            t = min(cX[frozenset(S)] + cR[frozenset(range(3)) - frozenset(S)] for r in range(4) for S in itertools.combinations(range(3), r))
            for s, n, E, tri in sorted(lst, key=lambda z: (z[0], z[1])):
                b = 9 * t - 2 - s
                if best[1] and (b < best[0] or (b == best[0] and n >= best[1][0])): break
                ok, why = valid(X, n, E, tri, d)
                if ok: best = (b, (n, s, t, E, tri)); break
        tot += 1
        ok = status == 'CLOSED' or best[0] >= v
        closed += ok; new += ok and status != 'CLOSED'
        tag = 'CLOSED' if status == 'CLOSED' else ('SWAP  ' if best[0] >= v else 'open  ')
        print(tag, '| swap bound %d' % best[0], '| gadget n=%d s=%d t=%d edges=%s parts=%s' % best[1] if best[1] else '', '|',
              m.group(3), m.group(4), 'd>=%d ==> s >= %d [L=%d census=%s]' % (d, v, L, m.group(8)))
    print('statements:', tot, '| closed by the engine or a valid swap:', closed, '| new by a swap:', new)
