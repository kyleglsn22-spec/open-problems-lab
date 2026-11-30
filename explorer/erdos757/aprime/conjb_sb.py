"""On-call 23: the (S-b) test on circuits Z whose three doors form an edge (from conjb_dooredge.py's family).

For each Z (c edges on c + 1 points, doors = the three degree-2 points, door edge d1d2d3, (K1) on Z):
a(D) = 4c + 3 - 9 tau_Z(D) (tau_Z(D) = least transversal of Z containing D), and
sigma = max(max_i a_i - 2, max_{i<j} a_ij + 7, a_123 + 7) = slack of Z + G0 + three links, where G0 = y, x1, x2, x3
with edge x1x2x3 and links d_i y x_i. sigma is also computed directly from that graph as a check. Where sigma <= -2,
for each circuit edge g != d1d2d3 with Z - g in Q: are the points of g forced in (Z - g) + G0 + links?
usage: python3 conjb_sb.py classes.pkl
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8


def tau_with(n, E, D=()):
    em = [sum(1 << v for v in e) for e in E]; dm = sum(1 << v for v in D); best = 99
    for T in range(1 << n):
        if T & dm == dm and all(T & m for m in em): best = min(best, bin(T).count('1'))
    return best


def inQ(n, E):
    h = H(n)
    for e in E:
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
    return not has_f7(h) and not has_q8(h)


cl = pickle.load(open(sys.argv[1], 'rb')); rows = []; st = collections.Counter()
for n, E in cl:
    if len(E) != n - 2: continue
    deg = collections.Counter(v for e in E for v in e)
    ones = [v for v in range(n) if deg[v] == 1]
    if len(ones) != 3 or any(deg[v] not in (1, 3) for v in range(n)): continue
    adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    if any(frozenset(p) in adj for p in itertools.combinations(ones, 2)): continue
    Z = list(E) + [tuple(ones)]; c = len(Z)
    A = lambda D: 4 * c + 3 - 9 * tau_with(n, Z, D)
    a0 = A(()); ai = [A((d,)) for d in ones]; aij = [A(p) for p in itertools.combinations(ones, 2)]; a3 = A(tuple(ones))
    sigma = max(max(ai) - 2, max(aij) + 7, a3 + 7)
    y, x = n, [n + 1, n + 2, n + 3]
    G = Z + [tuple(x)] + [tuple(sorted((d, y, xi))) for d, xi in zip(ones, x)]
    direct = 3 * (n + 4) + len(G) - 9 * tau_with(n + 4, G)
    st['circuits'] += 1; st['formula == direct'] += (sigma == direct)
    st[f'sigma {sigma}'] += 1
    rows.append((n, a0, ai, aij, a3, sigma, direct))
    if sigma <= -2:
        for g in Z:
            if g == tuple(ones): continue
            Zg = [e for e in Z if e != g]
            if not inQ(n, Zg): continue
            Gg = Zg + G[len(Z):]; t = tau_with(n + 4, Gg)
            forced = all(tau_with(n + 4, Gg, (v,)) > t for v in g)
            st['sigma<=-2: g with Z-g in Q'] += 1; st['... and g forced (FULL CONDITION)'] += forced
            if forced: print("FULL CONDITION HOLDS", n, Z, g)
print(dict(st))
for r in rows[:12]: print("n, a0, a_i, a_ij, a_123, sigma, direct:", r)
