"""Hard-triple census (notes 757-45, data; idea seat's HT-1, HT-2, HT-4), on the Q8-free slack-2 classes of the
near-tight list (15 and 17 points).

A pair is two points of R not inside an R-edge that meets some minimum transversal. A triple of distinct pairs is
HARD when no minimum transversal meets all three. S = the points of the three pairs; f(Y) = e[Y] - |Y| (sparsity of
R is f <= -2 on sets of at least 2 points).
  shapes  (HT-1): small (|S| < 6); B "prism" (two disjoint edges, each pair meets both); A "F7 minus a line" (an edge
          with one point of each pair and a centre c outside S whose lines join each a_i to a non-partner b); E (some
          edge meets every pair, not A or B); none.
  dense   (HT-2): the least |Y| among sets Y containing S that maximise f.
  band    (HT-4): for hard triples sharing two pairs, f(Y n Y') and f(Y u Y') (maximisers chosen to minimise the
          intersection), and the longest chain of hard triples on at most 6 pairs, consecutive ones sharing two pairs.
usage: python3 conjb_ht_census.py shapes|dense|band
"""
import sys, collections, itertools
import numpy as np
MODE = sys.argv[1] if len(sys.argv) > 1 else 'shapes'
sys.argv = sys.argv[:1] + ['99']
import os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import conjb_r1_realise as R


def shape(E, pairs):
    S = set().union(*pairs)
    if len(S) < 6: return 'small'
    Es = [set(e) for e in E]
    trans = [e for e in Es if all(len(e & set(p)) == 1 for p in pairs)]
    for ea in trans:
        for eb in trans:
            if not ea & eb and ea | eb == S: return 'B'
    for ea in trans:
        a = {next(iter(ea & set(p))): next(iter(set(p) - ea)) for p in pairs}
        others = S - ea
        for c in set().union(*Es) - S:
            ok = True
            for ai, partner in a.items():
                if not any(e == {c, ai, b} for e in Es for b in others if b != partner): ok = False; break
            if ok: return 'A'
    if trans: return 'E'
    return 'none'



def hard_triples(n, E):
    tau, M = R.min_transversals(n, E)
    pm = [sum(1 << k for k, T in enumerate(M) if (T >> v) & 1) for v in range(n)]
    cov = {p for e in E for p in itertools.combinations(sorted(e), 2)}
    bymask = collections.defaultdict(list)
    for a, b in itertools.combinations(range(n), 2):
        if (a, b) in cov: continue
        mk = pm[a] | pm[b]
        if mk: bymask[mk].append((a, b))
    K = sorted(bymask); out = []
    for i, x in enumerate(K):
        for j in range(i, len(K)):
            for k in range(j, len(K)):
                y, z = K[j], K[k]
                if x & y & z: continue
                for p1 in bymask[x]:
                    for p2 in bymask[y]:
                        if j == i and p2 <= p1: continue
                        for p3 in bymask[z]:
                            if k == j and p3 <= p2: continue
                            out.append((p1, p2, p3))
    pmask = lambda p: pm[p[0]] | pm[p[1]]
    return out, pmask


def ftables(n, E):
    N = 1 << n; Y = np.arange(N, dtype=np.int64)
    pc = np.zeros(N, dtype=np.int64)
    for v in range(n): pc += (Y >> v) & 1
    ec = np.zeros(N, dtype=np.int64)
    for e in E:
        mk = sum(1 << v for v in e); ec += ((Y & mk) == mk)
    return Y, pc, ec


def main():
    st = collections.Counter(); seg = collections.Counter(); sub = 0; classes = 0
    for n, E, s, t in R.load():
        if s != 2 or n not in (15, 17): continue
        T, pmask = hard_triples(n, E)
        if not T: continue
        if MODE == 'shapes':
            for prs in T:
                st[(n, shape(E, prs))] += 1
                if any(not pmask(a) & pmask(b) for a, b in itertools.combinations(prs, 2)): sub += 1
            continue
        Y, pc, ec = ftables(n, E); f = ec - pc
        if MODE == 'dense':
            key = (f + 64) * 64 + (63 - pc)
            for b in range(n):
                idx = Y[(Y >> b) & 1 == 0]; key[idx] = np.maximum(key[idx], key[idx | (1 << b)])
            for prs in T:
                kv = int(key[sum(1 << v for p in prs for v in p)]); val = kv // 64 - 64; size = 63 - kv % 64
                st[(n, shape(E, prs), size, val + size, val)] += 1
            continue
        if n != 17: continue
        Ts = [frozenset(x) for x in T]
        adj = [(a, b) for a, b in itertools.combinations(range(len(Ts)), 2) if len(Ts[a] & Ts[b]) == 2]
        if not adj: continue
        classes += 1
        sup = f.copy()
        for b in range(n):
            idx = Y[(Y >> b) & 1 == 0]; sup[idx] = np.maximum(sup[idx], sup[idx | (1 << b)])
        mx = {}
        def maxi(x):
            if x not in mx:
                Sm = sum(1 << v for p in Ts[x] for v in p)
                mx[x] = [int(c) for c in Y[((Y & Sm) == Sm) & (f == sup[Sm])]]
            return mx[x]
        for a, b in adj:
            best = min(((int(f[ya & yb]), int(f[ya | yb])) for ya in maxi(a) for yb in maxi(b)))
            st[best] += 1
        g = collections.defaultdict(list)
        for a, b in adj: g[a].append(b); g[b].append(a)
        longest = [1, None]
        def dfs(path, used):
            if len(path) > longest[0]: longest[0] = len(path); longest[1] = list(path)
            for nb in g[path[-1]]:
                if nb in path: continue
                u2 = used | Ts[nb]
                if len(u2) <= 6: dfs(path + [nb], u2)
        for a in g: dfs([a], set(Ts[a]))
        fu = None
        for combo in itertools.islice(itertools.product(*[maxi(x) for x in longest[1]]), 2000):
            U = 0
            for c in combo: U |= c
            fu = int(f[U]) if fu is None else min(fu, int(f[U]))
        seg[(longest[0], fu)] += 1
    if MODE == 'band':
        print('17-point classes with two hard triples sharing two pairs:', classes)
        print("(f(Y n Y'), f(Y u Y')) over adjacent pairs:")
    for k in sorted(st): print(' ', k, st[k])
    if MODE == 'shapes': print('triples with a hard sub-pair:', sub)
    if MODE == 'band':
        print('longest band segment per class (length, least f of the union of maximisers):')
        for k in sorted(seg): print(' ', k, seg[k])


if __name__ == "__main__":
    main()
