"""HT5'' scan on the slack-1 cell (21,19,9) of class C with maximum degree <= 5 (Erdős #757, ATOM3.md section 11).

Input: a cell file from cell25/engine.py (lines "C n m a.b.c ..."; here cell_21_19_9_D5.txt, 34,831 classes).
For every class that does NOT contain Q8 (aprime_core.has_q8), list its HT5 configurations exactly as
atom3_ht5_sparse.py does: a non-co-edge pair p,q and a triple x1,x2,x3 (not an edge) such that no tight transversal
(minimum vertex cover, size tau) containing p or q contains two of x1,x2,x3.  For each configuration report the size of a
smallest set S containing x1,x2,x3,p,q with e(S) >= |S|-2 (a tight set; 0 = none at all) and, for that smallest set,
tau(S), slack 3|S|+e(S)-9 tau(S), and the number of M-edges leaving S (as atom3_ht5_cut.py does for a 12-set).
Optional --extra: the N-construction (see EXTRA below).
usage: python3 atom3_ht5_21.py CELLFILE [--nproc K] [--limit N] [--extra] > log
"""
import sys, itertools, collections, multiprocessing as mp, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import H, has_q8


def load(path):
    for l in open(path):
        if not l.startswith('C '): continue
        a = l.split(); n, m = int(a[1]), int(a[2])
        yield n, m, [tuple(map(int, x.split('.'))) for x in a[3:]]


def covers(n, masks, t):
    """all vertex sets (bitmasks) of size exactly t that meet every edge."""
    out = set()
    def rec(S, size):
        for mm in masks:
            if not mm & S:
                if size == t: return
                for v in range(n):
                    if mm >> v & 1: rec(S | 1 << v, size + 1)
                return
        # S is a cover with |S| = size <= t; pad up to t (only possible when size < t, but tau = t so size == t)
        if size == t: out.add(S)
    rec(0, 0)
    return out


def tau_of(masks, S):
    vs = [u for u in range(S.bit_length()) if S >> u & 1]
    for k in range(len(vs) + 1):
        for c in itertools.combinations(vs, k):
            b = sum(1 << v for v in c)
            if all(b & mm for mm in masks if mm & S == mm): return k


def process(args):
    idx, n, m, E = args
    t = (3 * n + m - 1) // 9
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    if has_q8(h): return idx, 'Q8', []
    masks = [sum(1 << u for u in e) for e in E]
    T = covers(n, masks, t)
    Es = {frozenset(e) for e in E}
    pairs_in_edge = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    res = []
    for p, q in itertools.combinations(range(n), 2):
        if frozenset((p, q)) in pairs_in_edge: continue
        good = [S for S in T if S >> p & 1 or S >> q & 1]
        if not good: continue
        candm = 0
        for S in good: candm |= S
        cand = [u for u in range(n) if u not in (p, q) and candm >> u & 1]
        badm = {u: 0 for u in cand}               # u -> mask of v that share some good S with u
        for S in good:
            sc = S & sum(1 << u for u in cand)
            for u in cand:
                if sc >> u & 1: badm[u] |= sc
        for a, b in itertools.combinations(cand, 2):
            if badm[a] >> b & 1: continue
            for c in cand:
                if c <= b: continue
                if badm[a] >> c & 1 or badm[b] >> c & 1: continue
                xs = (a, b, c)
                if frozenset(xs) in Es: continue
                res.append(((p, q), xs, analyse(n, E, masks, xs + (p, q))))
    return idx, 'ok', res


def analyse(n, E, masks, five):
    f = sum(1 << u for u in five); rest = [u for u in range(n) if not f >> u & 1]
    for r in range(len(rest) + 1):
        for c in itertools.combinations(rest, r):
            S = f | sum(1 << u for u in c)
            inner = [mm for mm in masks if mm & S == mm]
            sz = bin(S).count('1')
            if len(inner) >= sz - 2:
                tz = tau_of(masks, S)
                cut = sum(1 for mm in masks if 0 < bin(mm & S).count('1') < 3)
                return (sz, tz, 3 * sz + len(inner) - 9 * tz, cut)
    return (0, 0, 0, 0)


if __name__ == '__main__':
    argv = sys.argv[1:]
    if not argv: sys.exit(__doc__)
    path = argv[0]; nproc = int(argv[argv.index('--nproc') + 1]) if '--nproc' in argv else 3
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else None
    jobs = [(i, n, m, E) for i, (n, m, E) in enumerate(load(path))]
    if limit: jobs = jobs[:limit]
    t0 = time.time(); stat = collections.Counter(); ncls = 0; withht5 = 0; noset = []
    with mp.Pool(nproc) as pool:
        for k, (idx, kind, res) in enumerate(pool.imap_unordered(process, jobs, chunksize=20)):
            if kind == 'Q8': stat['classes containing Q8 (dropped)'] += 1; continue
            ncls += 1
            if res: withht5 += 1
            for pq, xs, (sz, tz, sl, cut) in res:
                stat[('HT5 configuration: smallest tight set size', sz)] += 1
                stat[('  tau(S), slack(S), edges leaving S for the smallest tight set', tz, sl, cut)] += 1
                if sz == 0 and len(noset) < 10: noset.append((jobs[idx][3], xs, pq))
            if k % 2000 == 0: print('progress', k, len(jobs), round(time.time() - t0), file=sys.stderr, flush=True)
    print('classes read', len(jobs)); print('Q8-free classes', ncls); print('Q8-free classes with HT5', withht5)
    print('HT5 configurations', sum(v for k, v in stat.items() if isinstance(k, tuple) and k[0].startswith('HT5')))
    for k in sorted(stat, key=str): print(k, stat[k])
    print('configurations with NO tight set (size 0):', noset if noset else 'none')
    print('seconds', round(time.time() - t0))
