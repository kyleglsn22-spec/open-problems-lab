"""census_items: the per-class loop of atom3_census.py as a function, for adding extra classes to a census (ATOM3B.md §3)."""
import pickle, itertools, collections, sys
def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]
def census_items(items, prof, minn, only_parts=None):
    SUBS = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
    for n, E in items:
        em = [sum(1 << v for v in e) for e in E]
        k = 0
        while not trans(n, em, k): k += 1
        s = 3 * n + len(E) - 9 * k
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
            lab = {}; pat = []
            for P in tri: pat.append(tuple(lab.setdefault(v, len(lab)) for v in P))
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
            kap = min(best[pm], 5)
            key = (sizes, tuple(pat), tuple(cvec), fl, kap)
            if s < prof.get(key, 99) or (s == prof.get(key, 99) and n < minn.get(key, 99)): prof[key] = s; minn[key] = n
        print('class n=%d m=%d tau=%d s=%d done' % (n, len(E), k, s), flush=True)
