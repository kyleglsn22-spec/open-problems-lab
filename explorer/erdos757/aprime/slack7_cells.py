"""Slack-7 cells (14,10,5), (17,10,6), (20,10,7) of class C: forced-point distribution and the leaf + pair flag
(Erdős #757, hard-core thread; extends leaf_pair_scan.py, which stopped at 12 points).
A-slack 3n + m - 9 tau = 7 in all three cells.  Input: cell files of ../cell25/engine.py (all connected members of C
with maximum degree <= D, D = floor((n-1)/2) so complete: cells 14,10,5 D6; 17,10,6 D8; 20,10,7 D9).
Per class: drop it if it contains Q8 (aprime_core.has_q8); otherwise tau and forced points (forced_vertices.forced,
cross-checked by atom3c_eq7.inQ / tau / forced whenever >= 3 forced points).  Flag: >= 3 forced points, a forced leaf
(forced point of degree 1) AND two forced points in a common edge.
usage: python3 slack7_cells.py CELLFILE [NPROC]
"""
import sys, os, collections, itertools, time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ARGS = sys.argv[1:]; sys.argv = [sys.argv[0], '3']   # forced_vertices reads argv[1] at import
import forced_vertices as fv
import atom3c_eq7 as eq
from aprime_core import H, alpha, has_q8


def load(path):
    for l in open(path):
        if l.startswith('C '):
            a = l.split(); yield int(a[1]), [tuple(map(int, x.split('.'))) for x in a[3:]]


def evaluate(item):
    n, E = item
    h = H(n)
    for e in E: h.add(tuple(sorted(e)))
    if has_q8(h): return ('Q8',)
    m = len(E); a = alpha(n, E); t = n - a
    assert 3 * n + m - 9 * t == 7
    F = fv.forced(n, E, a)
    if len(F) >= 3:
        assert eq.inQ(n, list(E)) and sorted(F) == eq.forced(n, list(E)) and eq.tau(n, list(E)) == t
    deg = collections.Counter(v for e in E for v in e)
    leaves = [v for v in F if deg[v] == 1]
    pairs = [(p, q) for p, q in itertools.combinations(F, 2) if any(p in e and q in e for e in E)]
    return ('ok', len(F), bool(leaves), bool(pairs), E, F, leaves, pairs, t)


if __name__ == '__main__':
    path = ARGS[0]; nproc = int(ARGS[1]) if len(ARGS) > 1 else 3
    items = list(load(path)); t0 = time.time()
    n, m = map(int, os.path.basename(path).split('_')[1:3])
    if not items:
        print('CELL', (n, m), 'classes in file 0 (the cell is EMPTY)'); sys.exit(0)
    dist = collections.Counter(); q8 = 0; big = L = P = 0; flagged = []; tt = set()
    with Pool(nproc) as pool:
        for k, r in enumerate(pool.imap_unordered(evaluate, items, chunksize=50)):
            if r[0] == 'Q8': q8 += 1; continue
            _, nf, hasL, hasP, E, F, leaves, pairs, t = r; tt.add(t); dist[nf] += 1
            if nf >= 3:
                big += 1; L += hasL; P += hasP
                if hasL and hasP: flagged.append((E, F, leaves, pairs)); print('FLAG', n, m, t, E, F, leaves, pairs, flush=True)
            if k % 10000 == 0: print('progress', k, len(items), round(time.time() - t0), file=sys.stderr, flush=True)
    print('CELL', (n, m, sorted(tt)), 'classes in file', len(items), 'contain Q8', q8, 'Q8-free', len(items) - q8,
          'forced-count distribution', dict(sorted(dist.items())), '>=3 forced', big, 'with forced leaf', L,
          'with forced pair in an edge', P, 'FLAGGED (leaf and pair)', len(flagged), 'seconds', round(time.time() - t0))
