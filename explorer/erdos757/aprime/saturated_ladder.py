"""Idea-seat on-call 38 tests L1-L3: reverse steps on saturated members of Q (m = n - 2).

H1: delete a leaf (its point and its edge). The result is a subgraph, so it is always in Q and stays saturated.
H2: delete a degree-2 point v (edges vab, vcd) and add one triple g inside {a,b,c,d}. Kept if the result is in Q
(linear, sparse, F7-free, Q8-free). Saturated members are connected (one edge component, no isolated point).
L1: every saturated class on disk (connected Q8-free classes up to 12 points) plus the nine blocks: which have no
reverse step landing in Q. L2: a reverse path from the reader members S_0, S_1, S_2. L3: the 12-point slack-1 classes.
usage: python3 saturated_ladder.py CLASSES_PKL
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from f3_hunt import build, reader, relabel
from aprime_core import alpha
from blocks import BLOCKS, aps


def slack(n, E):
    return 3 * n + len(E) - 9 * (n - alpha(n, E))


def steps(n, E):
    """list of (kind, n', E') reverse steps landing in Q"""
    deg = collections.Counter(v for e in E for v in e); out = []
    for v in range(n):
        if deg[v] == 1:
            out.append(('H1',) + relabel(n, E, {v}))
        elif deg[v] == 2:
            ev = [e for e in E if v in e]; nb = sorted(set(ev[0] + ev[1]) - {v})
            rest = [e for e in E if v not in e]
            for g in itertools.combinations(nb, 3):
                n2, E2 = relabel(n, rest + [g], {v})
                if build(n2, E2) is not None: out.append(('H2',) + (n2, E2))
    return out


def main():
    cls = pickle.load(open(sys.argv[1], 'rb'))
    sat = [(n, list(E)) for n, E in cls if len(E) == n - 2]
    for name, A in BLOCKS.items():
        idx = {a: i for i, a in enumerate(sorted(A))}; sat.append((14, [tuple(idx[x] for x in e) for e in aps(A)]))
    print('saturated classes:', len(sat), '(up to 12 points, plus the 9 blocks)')
    stuck = collections.Counter(); tot = collections.Counter(); ex = collections.defaultdict(list)
    for n, E in sat:
        s = slack(n, E); st = steps(n, E); tot[(n, s)] += 1
        if not st:
            stuck[(n, s)] += 1
            if len(ex[(n, s)]) < 2: ex[(n, s)].append(E)
    print('L1: (n, slack): total, with no reverse step in Q')
    for key in sorted(tot): print('   ', key, tot[key], stuck[key], ex.get(key, ''))
    print('L3: 12-point saturated slack-1 classes')
    for n, E in sat:
        if n == 12 and slack(n, E) == 1:
            land = collections.Counter((k, slack(n2, E2)) for k, n2, E2 in steps(n, E))
            print('   ', E, dict(land))
    print('L2: reverse paths from the reader members (first legal step each time)')
    for K in range(3):
        n, E = reader(K); path = [(n, slack(n, E))]
        while n > 3:
            st = steps(n, E)
            if not st: path.append('stuck'); break
            k, n, E = st[0]; path.append((k, n, slack(n, E)))
        print('    S_%d:' % K, path, flush=True)


if __name__ == '__main__':
    main()


def dfs_path(n, E, budget=20000):
    """search for a reverse path down to the single edge; returns the path or the lowest stuck rung reached"""
    seen = set(); best = [None]; cnt = [0]

    def go(n, E, path):
        cnt[0] += 1
        if cnt[0] > budget: return None
        key = (n, tuple(sorted(E)))
        if key in seen: return None
        seen.add(key)
        if n == 3: return path
        st = steps(n, E)
        if not st and (best[0] is None or n < best[0][-1][1]): best[0] = path
        for k, n2, E2 in st:
            r = go(n2, E2, path + [(k, n2, slack(n2, E2))])
            if r: return r
        return None
    r = go(n, E, [('start', n, slack(n, E))])
    return r, best[0], cnt[0]


if __name__ == '__main__' and len(sys.argv) > 2 and sys.argv[2] == 'L2':
    pass
