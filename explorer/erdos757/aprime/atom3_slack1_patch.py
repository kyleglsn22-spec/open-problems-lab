"""ATOM3 section 13.8: cheap patches in slack-1 Q8-free webs.

A cheap patch of a web M is a pair (Y, I): I inside Y, Y not all of M, I meets every edge that meets Y, and
9|I| <= 3|Y| + e(Y), where e(Y) counts the edges meeting Y.  For a given I the best Y is the set of points on no
edge missed by I, so the search runs over I only.  A patch is *trivial* when what is left, M - Y, is a single edge.

Part 1: every slack-1 Q8-free class of the near-tight catalogue (up to 19 points).  For each class: the least |I|
        with a cheap patch, and whether that least patch is trivial (|I| = tau - 1 forces this).
Part 2: the two classes of the cell (21,19,9) that have no cheap patch with |I| <= 6, searched over all |I| <= 8.
Part 3 (optional, argument = path of a cell file with lines "C n m e.e.e ..."): the whole cell, |I| <= 6 first,
        then all |I| for the classes that fail.  usage: atom3_slack1_patch.py [cellfile part nparts]
"""
import gzip, itertools, collections, os, sys, time
comb = itertools.combinations
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def load(path):
    for l in gzip.open(path, 'rt'):
        if not l.startswith('CLASS'): continue
        a = l.replace('(', '').replace(')', '').replace(',', '').split()
        n, m, t = map(int, a[1:4])
        yield n, m, t, a[6], [tuple(map(int, x.split('.'))) for x in a if x.count('.') == 2]

def cheap(n, E, rmax, rmin=1):
    """least-|I| cheap patch as (|Y|, e(Y), |I|), or None"""
    masks = [sum(1 << u for u in e) for e in E]
    for r in range(rmin, rmax + 1):
        for I in comb(range(n), r):
            Im = sum(1 << u for u in I); unmet = 0; eY = 0
            for mm in masks:
                if mm & Im: eY += 1
                else: unmet |= mm
            Y = n - bin(unmet).count('1')
            if Y == n: continue
            if 9 * r <= 3 * Y + eY: return (Y, eY, r)
    return None

def part1():
    st = collections.Counter()
    for n, m, t, q8, E in load(os.path.join(HERE, '..', 'tight', 'results', 'near_tight_classes.log.gz')):
        if 3 * n + m - 9 * t != 1 or q8 != '-': continue
        cp = cheap(n, E, t - 1)
        kind = 'none' if cp is None else ('trivial only' if n - cp[0] == 3 and m - cp[1] == 1 else 'non-trivial')
        st[((n, m, t), kind, cp)] += 1
    print('Part 1: slack-1 Q8-free classes of the near-tight catalogue; least cheap patch (|Y|, e(Y), |I|)')
    for k in sorted(st, key=str): print('  ', k, st[k])

EXC = [[(0, 1, 8), (0, 13, 14), (1, 11, 12), (2, 4, 5), (2, 9, 19), (3, 6, 7), (3, 10, 20), (4, 11, 19), (5, 12, 19),
        (6, 13, 20), (7, 14, 20), (8, 15, 18), (8, 16, 17), (9, 11, 17), (9, 12, 15), (10, 13, 16), (10, 14, 18),
        (15, 17, 19), (16, 18, 20)],
       [(0, 2, 4), (0, 11, 20), (1, 3, 5), (1, 12, 19), (2, 17, 20), (3, 18, 19), (4, 9, 20), (5, 10, 19), (6, 8, 13),
        (6, 10, 12), (7, 8, 14), (7, 9, 11), (8, 15, 16), (9, 15, 17), (10, 16, 18), (11, 13, 17), (12, 14, 18),
        (13, 15, 20), (14, 16, 19)]]

def part2():
    print('Part 2: the two classes of cell (21,19,9) with no cheap patch at |I| <= 6')
    for E in EXC:
        print('  ', E); print('     least cheap patch over all |I| <= 8:', cheap(21, E, 8))

def part3(path, part, nparts):
    from aprime_core import H, has_q8
    st = collections.Counter(); k = 0; t0 = time.time()
    for l in open(path):
        if not l.startswith('C '): continue
        k += 1
        if k % nparts != part: continue
        a = l.split(); n = int(a[1]); E = [tuple(map(int, x.split('.'))) for x in a[3:]]
        h = H(n)
        for e in E: h.add(tuple(sorted(e)))
        if has_q8(h): st['Q8']+= 1; continue
        cp = cheap(n, E, 6)
        if cp is None:
            cp = cheap(n, E, 8, 7); print('no patch at |I| <= 6: class', k, E, 'all |I|:', cp, flush=True)
        st[('least cheap patch', cp)] += 1
    print('Part 3 part', part, 'of', nparts, 'sec', int(time.time() - t0))
    for kk in sorted(st, key=str): print('  ', kk, st[kk])

if __name__ == '__main__':
    if len(sys.argv) > 1: part3(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]))
    else: part1(); part2()
