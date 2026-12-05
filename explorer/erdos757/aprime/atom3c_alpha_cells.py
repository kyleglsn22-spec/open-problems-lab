"""Shape (alpha) search (ATOM3C section 9) on cell files of cell25/engine.py, past 12 points (Erdős #757, hard-core thread).
Same logic as atom3c_alpha.py (copied, wrapped as a function so cells can be run in parallel, with Q8 classes dropped first):
for each connected Q8-free slack-5 class M' (3n+m-9tau = 5), choose pair-pairs (P_l, Q_l), l = 1..3, with
 - P_l, Q_l disjoint pairs, in no edge of M', no minimum transversal of M' meeting both (pair "good pp"),
 - for two l: some transversal of tau+1 points meets the four pairs, no minimum one does ("pairwise ok"),
 - three l: all six pairs distinct points >= 6, no transversal of tau+1 points meets all six ("triangle"),
then H = M' + x_l with edges x_l P_l, x_l Q_l + pencils k_l y x_l + g = k1k2k3; tau(H) = tau(M') + 4 ("tau ok") and H in Q (HIT).
usage: python3 atom3c_alpha_cells.py CELLFILE [NPROC] [START END]   (class index range, for chunking; prints one summary line)
"""
import sys, os, itertools, collections, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha, H, has_f7, has_q8


def inQ(n, E):
    h = H(n)
    for e in E:
        e = tuple(sorted(e))
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
        if not h.q8_ok(e): return False
    return not has_f7(h)


def why_not_Q(N, HE):
    """first reason H is not in Q: linearity, sparsity (smallest set S with e(S) >= |S|-1), F7, Q8."""
    h = H(N)
    for e in HE:
        e = tuple(sorted(e))
        if not h.linear_ok(e): return 'not linear'
        if not h.sparse_ok(e):
            E2 = [tuple(sorted(x)) for x in HE]      # smallest violating set in the whole of H
            verts = sorted({v for x in E2 for v in x})
            for r in range(3, len(verts) + 1):
                for S in itertools.combinations(verts, r):
                    Ss = set(S)
                    if sum(1 for x in E2 if set(x) <= Ss) >= r - 1:
                        return 'not sparse: smallest violating set has %d points carrying %d edges; set %s' % (r, sum(1 for x in E2 if set(x) <= Ss), list(S))
            return 'not sparse'
        h.add(e)
        if not h.q8_ok(e): return 'contains Q8'
    return 'contains F7' if has_f7(h) else 'in Q'


def msk(s):
    m = 0
    for v in s: m |= 1 << v
    return m


def load(path):
    for l in open(path):
        if l.startswith('C '):
            a = l.split(); yield int(a[1]), [tuple(map(int, x.split('.'))) for x in a[3:]]


def min_covers(n, em, t):
    """all vertex bitmasks of size exactly t meeting every edge mask (t = tau, so all are minimal): branch on the first uncovered edge."""
    out = set()
    def rec(S, size):
        for mm in em:
            if not mm & S:
                if size == t: return
                x = mm
                while x:
                    b = x & -x; x ^= b
                    rec(S | b, size + 1)
                return
        if size == t: out.add(S)
    rec(0, 0)
    return out


def has_cover(em, k):
    """is there a vertex set of at most k points meeting every mask in em?"""
    def rec(S, size):
        for mm in em:
            if not mm & S:
                if size == k: return False
                x = mm
                while x:
                    b = x & -x; x ^= b
                    if rec(S | b, size + 1): return True
                return False
        return True
    return rec(0, 0)


def process_fast(item):
    """same results as process(), with the transversal tests done by branching instead of listing all (t+1)-subsets:
    'some transversal of t+1 points meets the pairs A' <=> the edges plus the pairs have a hitting set of at most t+1 points."""
    n, E = item
    tot = collections.Counter(); out = []
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    if has_q8(h): tot[(n, 'contain Q8 (dropped)')] += 1; return tot, out
    a = alpha(n, E); t = n - a; s = 3 * n + len(E) - 9 * t
    assert s == 5
    tot[(n, 'M')] += 1
    em = [msk(e) for e in E]
    T0 = sorted(min_covers(n, em, t))
    inedge = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    pairs = [msk(p) for p in itertools.combinations(range(n), 2) if frozenset(p) not in inedge]
    hit = {p: sum(1 << i for i, T in enumerate(T0) if T & p) for p in pairs}
    G = [(P, Q) for P, Q in itertools.combinations(pairs, 2) if not P & Q and not hit[P] & hit[Q]]
    tot[(n, 'good pp')] += len(G)
    comp = collections.defaultdict(set)
    for i, j in itertools.combinations(range(len(G)), 2):
        A = G[i] + G[j]
        if len(set(A)) < 4: continue
        if hit[G[i][0]] & hit[G[i][1]] & hit[G[j][0]] & hit[G[j][1]]: continue   # (never: hit[P] & hit[Q] == 0), kept for symmetry
        if not has_cover(em + list(A), t + 1): continue
        comp[i].add(j); comp[j].add(i); tot[(n, 'pairwise ok')] += 1
    for i in comp:
        for j in comp[i]:
            if j <= i: continue
            for k in comp[i] & comp[j]:
                if k <= j: continue
                A = G[i] + G[j] + G[k]
                if len(set(A)) < 6: continue
                if has_cover(em + list(A), t + 1): continue
                tot[(n, 'triangles')] += 1
                x = [n, n + 1, n + 2]; y = n + 3; kk = [n + 4, n + 5, n + 6]
                HE = [tuple(e) for e in E]
                for l, (P, Q) in enumerate((G[i], G[j], G[k])):
                    for R in (P, Q): HE.append((x[l],) + tuple(v for v in range(n) if R >> v & 1))
                    HE.append((kk[l], y, x[l]))
                HE.append(tuple(kk)); N = n + 7
                if N - alpha(N, HE) != t + 4: tot[(n, 'tau bad')] += 1; continue
                tot[(n, 'tau ok')] += 1
                q = inQ(N, HE)
                out.append("TAU-OK n=%d M'=%s pairs=%s H(n=%d,x=%s,y=%d,k=%s)=%s inQ %s (%s)" % (n, E, [[v for v in range(n) if R >> v & 1] for R in G[i] + G[j] + G[k]], N, x, y, kk, HE, q, why_not_Q(N, HE)))
                if q: tot[(n, 'HIT')] += 1; out.append("HIT")
    return tot, out


def process(item):
    n, E = item
    tot = collections.Counter(); out = []
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    if has_q8(h): tot[(n, 'contain Q8 (dropped)')] += 1; return tot, out
    a = alpha(n, E); t = n - a; s = 3 * n + len(E) - 9 * t
    assert s == 5 and inQ(n, E)
    tot[(n, 'M')] += 1
    em = [msk(e) for e in E]
    T0 = []; T1 = []
    for k, L in ((t, T0), (t + 1, T1)):
        for T in itertools.combinations(range(n), k):
            m = msk(T)
            if all(m & e for e in em): L.append(m)
    inedge = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    pairs = [msk(p) for p in itertools.combinations(range(n), 2) if frozenset(p) not in inedge]
    G = [(P, Q) for P, Q in itertools.combinations(pairs, 2) if not P & Q and not any(T & P and T & Q for T in T0)]
    tot[(n, 'good pp')] += len(G)
    def meets(T, X): return all(T & p for p in X)
    comp = collections.defaultdict(set)
    for i, j in itertools.combinations(range(len(G)), 2):
        A = G[i] + G[j]
        if len(set(A)) < 4: continue
        if any(meets(T, A) for T in T0): continue
        if not any(meets(T, A) for T in T1): continue
        comp[i].add(j); comp[j].add(i); tot[(n, 'pairwise ok')] += 1
    for i in comp:
        for j in comp[i]:
            if j <= i: continue
            for k in comp[i] & comp[j]:
                if k <= j: continue
                A = G[i] + G[j] + G[k]
                if len(set(A)) < 6: continue
                if any(meets(T, A) for T in T1): continue
                tot[(n, 'triangles')] += 1
                x = [n, n + 1, n + 2]; y = n + 3; kk = [n + 4, n + 5, n + 6]
                HE = [tuple(e) for e in E]
                for l, (P, Q) in enumerate((G[i], G[j], G[k])):
                    for R in (P, Q): HE.append((x[l],) + tuple(v for v in range(n) if R >> v & 1))
                    HE.append((kk[l], y, x[l]))
                HE.append(tuple(kk)); N = n + 7
                if N - alpha(N, HE) != t + 4: tot[(n, 'tau bad')] += 1; continue
                tot[(n, 'tau ok')] += 1
                q = inQ(N, HE)
                out.append("TAU-OK n=%d M'=%s pairs=%s H(n=%d,x=%s,y=%d,k=%s)=%s inQ %s (%s)" % (n, E, [[v for v in range(n) if R >> v & 1] for R in G[i] + G[j] + G[k]], N, x, y, kk, HE, q, why_not_Q(N, HE)))
                if q: tot[(n, 'HIT')] += 1; out.append("HIT")
    return tot, out


if __name__ == '__main__':
    path = sys.argv[1]; nproc = int(sys.argv[2]) if len(sys.argv) > 2 and sys.argv[2].isdigit() else 3
    items = list(load(path))
    lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, len(items))
    items = items[lo:hi]; tot = collections.Counter(); t0 = time.time()
    with Pool(nproc) as pool:
        for k, (c, out) in enumerate(pool.imap_unordered(process_fast if '--slow' not in sys.argv else process, items, chunksize=10)):
            tot.update(c)
            for l in out: print(l, flush=True)
            if k % 2000 == 0: print('progress', k, len(items), round(time.time() - t0), file=sys.stderr, flush=True)
    print('CELLFILE', os.path.basename(path), 'range', lo, hi, 'classes', len(items), sorted(tot.items(), key=str), 'seconds', round(time.time() - t0))
