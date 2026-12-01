"""Double cores (DOORS.md section 12): unions K = O1 + O2 of two distinct copies of F7 or Q8 that share the edge efx,
with K linear and K - efx sparse, F7-free and Q8-free (K - efx is part of L). Classes are deduplicated by a
Weisfeiler-Lehman key together with the K-degrees of the efx points, so a merge never mixes shapes with different
efx degrees; every shape whose efx points all have K-degree <= 3 is printed in full. For each shape: the largest K-degree of a point of efx.
usage: python3 conjb_mixed_cores.py   (about 45 s)
"""
import itertools, os, sys, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from aprime_core import H, has_f7, has_q8
F7 = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
Q8 = [(0,3,5),(0,4,6),(1,4,5),(1,6,7),(2,3,6),(2,5,7)]
T = {'F7': (F7, 7), 'Q8': (Q8, 8)}
def sparse(n, E):
    for S in range(1, 1 << n):
        k = bin(S).count('1')
        if k < 2: continue
        e = sum(1 for f in E if all(S >> v & 1 for v in f))
        if e > k - 2: return False
    return True
def linear(E):
    seen = set()
    for f in E:
        for p in itertools.combinations(sorted(f), 2):
            if p in seen: return False
            seen.add(p)
    return True
def wl(n, E):
    col = [0]*n
    for _ in range(4):
        sig = []
        for v in range(n):
            sig.append((col[v], tuple(sorted(tuple(sorted(col[u] for u in f if u != v)) for f in E if v in f))))
        m = {s: i for i, s in enumerate(sorted(set(sig)))}
        col = [m[s] for s in sig]
    return (n, len(E), tuple(sorted(col)), tuple(sorted(tuple(sorted(col[v] for v in f)) for f in E)))
out = collections.defaultdict(dict)
surv_labelled = set()
for t1, (E1, n1) in T.items():
    for efx in E1:
        old = [v for v in range(n1) if v not in efx]
        for t2, (E2, n2) in T.items():
            for g in E2:
                rest = [v for v in range(n2) if v not in g]
                for perm in itertools.permutations(efx):
                    base = dict(zip(g, perm))
                    def rec(i, mp, nxt):
                        if i == len(rest):
                            yield dict(mp), nxt; return
                        v = rest[i]
                        for w in old:
                            if w in mp.values(): continue
                            mp[v] = w; yield from rec(i + 1, mp, nxt); del mp[v]
                        mp[v] = nxt; yield from rec(i + 1, mp, nxt + 1); del mp[v]
                    for mp, n in rec(0, dict(base), n1):
                        E2m = {tuple(sorted(mp[v] for v in f)) for f in E2}
                        S1 = {tuple(sorted(f)) for f in E1}
                        if E2m == S1: continue
                        U = sorted(S1 | E2m)
                        if not linear(U): continue
                        Lm = [f for f in U if f != tuple(sorted(efx))]
                        h = H(n)
                        for f in Lm: h.add(f)
                        if has_f7(h) or has_q8(h): continue
                        if not sparse(n, Lm): continue
                        dg = collections.Counter(v for f in U for v in f)
                        key = (wl(n, U), tuple(sorted(dg[v] for v in efx)))  # efx degrees in the key: no shape hides behind a WL twin
                        out[(t1, t2)].setdefault(key, (n, U, tuple(sorted(efx))))
                        if max(dg[v] for v in efx) <= 3: surv_labelled.add((n, tuple(U), tuple(sorted(efx))))
seen = set()
for k, d in out.items():
    print(k, len(d), "WL classes;", dict(collections.Counter((n, len(U)) for n, U, e in d.values())))
for k, d in out.items():
    for key, (n, U, efx) in d.items():
        if key in seen: continue
        seen.add(key)
        deg = collections.Counter(v for f in U for v in f)
        mx = max(deg[v] for v in efx)
        print("  %s n=%d m=%d efx=%s max degree on efx = %d %s" % (k, n, len(U), efx, mx, U if mx <= 3 else ""))
print(len(seen), "distinct shapes (by WL key + efx degrees);", len(surv_labelled), "labelled unions with every efx point of K-degree <= 3")
