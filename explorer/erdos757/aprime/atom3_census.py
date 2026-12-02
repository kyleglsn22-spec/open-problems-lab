"""Census of 3-cut side profiles realised by small connected classes and the blocks (ATOM3.md; data).
For every class G and every choice of three parts (points or pairs not inside a G-edge): key = (sizes, sharing
pattern, c over the 7 nonempty S, forced flags, delta), delta = least |S| - e[S] over point sets S containing all part
points (capped at 5); value = least slack. usage: python3 atom3_census.py SMAX CLASSES.pkl [all11] [OUT.pkl]"""
import pickle, itertools, collections, sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'slack'))
import blocks
SMAX = int(sys.argv[1])   # keep classes with slack <= SMAX (and every class with at most 11 points if ALL11 is set)
ALL11 = len(sys.argv) > 3 and sys.argv[3] == "all11"
cl = pickle.load(open(sys.argv[2], 'rb'))   # make_classes_pkl.py 12 OUT.pkl
def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]
items = []
for n, E in cl:
    em = [sum(1 << v for v in e) for e in E]
    k = 0
    while not trans(n, em, k): k += 1
    s = 3 * n + len(E) - 9 * k
    if s <= SMAX or (ALL11 and n <= 11): items.append((n, [tuple(e) for e in E], k, s))
for name, A in blocks.BLOCKS.items():
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    items.append((14, [tuple(sorted(idx[x] for x in e)) for e in blocks.aps(A)], 6, 0))
print(len(items), "classes", flush=True)
SUBS = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
prof = collections.defaultdict(lambda: 99)   # key (sizes, pattern, cvec, fl) -> least slack ; also min n
minn = {}
for n, E, k, s in items:
    em = [sum(1 << v for v in e) for e in E]
    fams = [trans(n, em, k + j) for j in range(4)]
    cov = {p for e in E for p in itertools.combinations(sorted(e), 2)}
    cands = [(v,) for v in range(n)] + [p for p in itertools.combinations(range(n), 2) if p not in cov]
    mask = {}
    for P in cands:
        mask[P] = [sum(1 << i for i, T in enumerate(F) if any(T >> v & 1 for v in P)) for F in fams]
    forced = [not any(T >> v & 1 for T in fams[0]) for v in range(n)]
    best = [bin(b).count('1') - sum(1 for m in em if m & b == m) for b in range(1 << n)]
    for bit in range(n):
        for b in range(1 << n):
            if not b >> bit & 1 and best[b | 1 << bit] < best[b]: best[b] = best[b | 1 << bit]
    for tri in itertools.combinations(cands, 3):
        pts = [v for P in tri for v in P]
        # linearity inside the side: two parts that are pairs may not be the same pair (combinations ensure distinct)
        lab = {}; pat = []
        for P in tri:
            pat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
        sizes = tuple(len(P) for P in tri)
        cvec = []
        for S in SUBS:
            for j in range(4):
                m = -1
                for i in S: m &= mask[tri[i]][j]
                if m: break
            else: j = 4
            cvec.append(j)
        fl = tuple(forced[v] for v in sorted(lab, key=lab.get))
        pm = sum(1 << v for v in set(pts))
        kap = min(best[pm], 5)   # least |S| - e[S] over sets S containing the crossing points
        key = (sizes, tuple(pat), tuple(cvec), fl, kap)
        if s < prof[key] or (s == prof[key] and n < minn[key]): prof[key] = s; minn[key] = n
pickle.dump((dict(prof), minn), open(sys.argv[4] if len(sys.argv) > 4 else 'atom3_census.pkl', 'wb'))
print(len(prof), "profiles", flush=True)
