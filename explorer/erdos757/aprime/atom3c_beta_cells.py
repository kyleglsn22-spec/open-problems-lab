"""Shape (beta) search (ATOM3C section 6, Lemma C6) on cell files of cell25/engine.py (Erdős #757, hard-core thread).

Shape (beta): M' = C + {f}, C connected with slack s(C) = 3n + m - 9 tau = 2, f an isolated point, and three points x_k
(k = 1..3) with the edge {x_k, f, q_k} (q_k in C) and the edge x_k + Q_k (Q_k a pair of C), plus y, k_1..k_3 with
pencils {k_k, y, x_k} and g = {k_1, k_2, k_3}.  So H = C + 8 new points f, x1, x2, x3, y, k1, k2, k3.
For each connected Q8-free class C of a slack-2 cell (Q8 classes are dropped first) the search counts:
 - 'good (q,Q)': q a point of C, Q a pair of points of C in no edge of C, q not in Q, and NO minimum transversal of C
   contains q and meets Q (condition A_k);
 - 'local triples' (B): three good pairs (q_k, Q_k) with distinct q's, distinct Q's, and no minimum transversal of C
   meeting all of Q1, Q2, Q3;
 - 'tau ok' (E): tau(H) = tau(C) + 4 for the H built from the triple;
 - 'HIT': H also lies in Q (linear, sparse, Q8-free, F7-free); the full edge list is printed.
Logic copied from /mnt/project-files/notes/erdos757-hardcore/beta_search.py (reads cl11.pkl), made to run on cell files,
with minimum transversals as bit masks and chunking by class index.
usage: python3 atom3c_beta_cells.py CELLFILE [NPROC] [START END]   (prints HIT lines and one summary line)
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


def msk(s):
    m = 0
    for v in s: m |= 1 << v
    return m


def load(path):
    for l in open(path):
        if l.startswith('C '):
            a = l.split(); yield int(a[1]), [tuple(map(int, x.split('.'))) for x in a[3:]]


def process(item):
    n, E = item
    tot = collections.Counter(); out = []
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    if has_q8(h): tot[(n, 'contain Q8 (dropped)')] += 1; return tot, out
    a = alpha(n, E); t = n - a; s = 3 * n + len(E) - 9 * t
    assert s == 2 and inQ(n, E)
    tot[(n, 'C')] += 1
    em = [msk(e) for e in E]
    MT = [msk(T) for T in itertools.combinations(range(n), t) if all(msk(T) & e for e in em)]
    inedge = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    pairs = [p for p in itertools.combinations(range(n), 2) if frozenset(p) not in inedge]
    good = []
    for q in range(n):
        for Q in pairs:
            if q in Q: continue
            qm, Qm = 1 << q, msk(Q)
            if not any(T & qm and T & Qm for T in MT): good.append((q, Q))
    tot[(n, 'good (q,Q)')] += len(good)
    if not good: return tot, out
    tot[(n, 'C with good')] += 1
    for (q1, Q1), (q2, Q2), (q3, Q3) in itertools.combinations(good, 3):
        if len({q1, q2, q3}) < 3 or len({Q1, Q2, Q3}) < 3: continue
        m1, m2, m3 = msk(Q1), msk(Q2), msk(Q3)
        if any(T & m1 and T & m2 and T & m3 for T in MT): continue
        tot[(n, 'local triples')] += 1
        f, x1, x2, x3, y, k1, k2, k3 = range(n, n + 8)
        HE = list(E) + [(x1, f, q1), (x2, f, q2), (x3, f, q3), (x1,) + tuple(Q1), (x2,) + tuple(Q2), (x3,) + tuple(Q3),
                        (k1, y, x1), (k2, y, x2), (k3, y, x3), (k1, k2, k3)]
        N = n + 8
        if N - alpha(N, HE) == t + 4:
            tot[(n, 'tau ok')] += 1
            if inQ(N, HE):
                tot[(n, 'HIT')] += 1
                out.append("HIT n=%d C=%s triples=%s full H=%s" % (n, E, [(q1, Q1), (q2, Q2), (q3, Q3)], HE))
    return tot, out


if __name__ == '__main__':
    path = sys.argv[1]; nproc = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    items = list(load(path))
    lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, len(items))
    items = items[lo:hi]; tot = collections.Counter(); t0 = time.time()
    with Pool(nproc) as pool:
        for k, (c, out) in enumerate(pool.imap_unordered(process, items, chunksize=10)):
            tot.update(c)
            for l in out: print(l, flush=True)
            if k % 2000 == 0: print('progress', k, len(items), round(time.time() - t0), file=sys.stderr, flush=True)
    print('CELLFILE', os.path.basename(path), 'range', lo, hi, 'classes', len(items), sorted(tot.items(), key=str), 'seconds', round(time.time() - t0))
