"""Block plus two pendant edges (ATOM3B.md §3; data). For each 14-point block B, point a and pairs P1, P2 of B (neither
inside an edge) with no minimum transversal of B through a meeting both pairs, X = B + {b} u P1 + {c} u P2 (b, c new).
Checks X in Q (linear, sparse, F7-free, Q8-free), tau(X) = 6, slack 8, a/b/c forced, and prints the profile of the parts
(a), (b), (c) as atom3_census.py would. With CENSUS.pkl OUT.pkl it also adds every 3-part profile of these X to the
census (same code as atom3_census.py). usage: python3 atom3b_blockpend.py [CENSUS.pkl OUT.pkl]"""
import sys, os, itertools, pickle
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'slack')); sys.path.insert(0, HERE)
import blocks
from aprime_core import H, has_f7, has_q8

def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]
def tau(n, em):
    k = 0
    while not trans(n, em, k): k += 1
    return k
def sparse_ok(n, E):
    em = [sum(1 << v for v in e) for e in E]
    return all(sum(1 for m in em if m & b == m) <= bin(b).count('1') - 2 for b in range(1, 1 << n) if bin(b).count('1') >= 2)
SUBS = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
def cvec(n, em, k, parts):
    fams = [trans(n, em, k + j) for j in range(4)]
    out = []
    for S in SUBS:
        for j in range(4):
            if any(all(any(T >> v & 1 for v in parts[i]) for i in S) for T in fams[j]): break
        else: j = 4
        out.append(j)
    return tuple(out)

xs = []
for name, A in blocks.BLOCKS.items():
    if name == 'MT': continue            # MT is isomorphic to S5
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    E = [tuple(sorted(idx[x] for x in e)) for e in blocks.aps(A)]
    em = [sum(1 << v for v in e) for e in E]
    MT = trans(14, em, 6)
    cov = {p for e in E for p in itertools.combinations(e, 2)}
    pairs = [p for p in itertools.combinations(range(14), 2) if p not in cov]
    pm = {p: (1 << p[0]) | (1 << p[1]) for p in pairs}
    cnt = 0
    for a in range(14):
        Ta = [T for T in MT if T >> a & 1]
        for P1, P2 in itertools.combinations(pairs, 2):
            if any(T & pm[P1] and T & pm[P2] for T in Ta): continue
            X = E + [tuple(sorted(P1 + (14,))), tuple(sorted(P2 + (15,)))]
            h = H(16); ok = True
            for e in X:
                if not h.linear_ok(e): ok = False; break
                h.add(e)
            if not ok or has_f7(h) or has_q8(h) or not sparse_ok(16, X): continue
            xm = [sum(1 << v for v in e) for e in X]
            k = tau(16, xm); s = 48 + len(X) - 9 * k
            mins = trans(16, xm, k)
            forced = [v for v in (a, 14, 15) if not any(T >> v & 1 for T in mins)]
            cv = cvec(16, xm, k, [(a,), (14,), (15,)])
            assert k == 6 and s == 8 and len(forced) == 3 and cv == (1, 1, 1, 1, 1, 2, 2), (name, a, P1, P2, k, s, forced, cv)
            cnt += 1; xs.append((16, X))
            print(name, 'a =', A[a], 'P1 =', (A[P1[0]], A[P1[1]]), 'P2 =', (A[P2[0]], A[P2[1]]), 'tau 6, slack 8, a b c forced, c =', cv)
    print(name, cnt, 'pieces', flush=True)
print('total', len(xs), 'pieces in Q (16 points, 14 edges, slack 8)')
if len(sys.argv) > 2:
    from atom3_census_lib import census_items
    prof, minn = pickle.load(open(sys.argv[1], 'rb'))
    census_items(xs, prof, minn)
    pickle.dump((prof, minn), open(sys.argv[2], 'wb'))
