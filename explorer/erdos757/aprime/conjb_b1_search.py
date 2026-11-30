"""On-call 20 request 4: direct search for (B1) pieces.

R: connected Q8-free member of C (so in Q) with at most NMAX points, slack s. Three distinct pairs P1, P2, P3 of R,
each not inside an edge, pairwise sharing at most one point. For a set S of pairs, k(S) = least number of extra points
a transversal of R needs to meet every pair in S (= alpha(R) - max independent set containing no pair of S).
Conditions: k({Pi,Pj}) = kp for all i < j with s + 8 - 9kp in [1, 6], and s + 12 - 9k(all three) in [1, 8].
(These force kp >= 1: no minimum transversal meets two of the pairs.) Regimes: (I) s <= 5, (II) s = 7,
(III) 11 <= s <= 14, (IV) s = 16. Survivors are listed with (s, N = number of endpoints, E = edges of R touching
the endpoints, endpoint degrees, k of each single pair).
usage: python3 conjb_b1_search.py NMAX [classes.pkl]
"""
import collections, itertools, os, pickle, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
NMAX = int(sys.argv[1]); PKL = sys.argv[2] if len(sys.argv) > 2 else None; sys.argv = [sys.argv[0], str(NMAX)]
import forced_vertices as fv
from aprime_core import alpha


def regime(s):
    return 'I' if 2 <= s <= 5 else 'II' if s == 7 else 'III' if 11 <= s <= 14 else 'IV' if s == 16 else None


def search(n, E, a, s, need_connect=None):
    """Survivors for one R; need_connect = list of component ids per point (pairs must connect all components)."""
    out = []; reg = regime(s)
    kp = next(k for k in range(1, 4) if 1 <= s + 8 - 9 * k <= 6)
    k3 = next(k for k in range(1, 5) if 1 <= s + 12 - 9 * k <= 8)
    em = [sum(1 << v for v in e) for e in E]
    ind = [S for S in range(1 << n) if all(S & m != m for m in em)]
    size = [bin(S).count('1') for S in ind]
    atleast = {t: sum(1 << i for i, z in enumerate(size) if z >= t) for t in range(a - 4, a + 1)}
    adj = {frozenset(p) for e in E for p in itertools.combinations(e, 2)}
    pairs = [p for p in itertools.combinations(range(n), 2) if frozenset(p) not in adj]
    cp = {p: sum(1 << i for i, S in enumerate(ind) if (S >> p[0]) & 1 and (S >> p[1]) & 1) for p in pairs}
    def k_of(ps):
        bad = 0
        for p in ps: bad |= cp[p]
        for k in range(0, 5):
            if atleast.get(a - k, 0) & ~bad: return k
        return 9
    good = collections.defaultdict(set)
    for p, q in itertools.combinations(pairs, 2):
        if len(set(p) & set(q)) <= 1 and k_of((p, q)) == kp: good[p].add(q); good[q].add(p)
    deg = collections.Counter(v for e in E for v in e)
    for p in pairs:
        for q in good[p]:
            if q <= p: continue
            for r in good[p] & good[q]:
                if r <= q or len(set(r) & set(p)) > 1: continue
                if need_connect is not None:
                    comp = {c: c for c in set(need_connect)}
                    def f(x):
                        while comp[x] != x: x = comp[x]
                        return x
                    for u, v in (p, q, r): comp[f(need_connect[u])] = f(need_connect[v])
                    if len({f(c) for c in comp}) > 1: continue
                if k_of((p, q, r)) != k3: continue
                pts = set(p) | set(q) | set(r)
                Etouch = sum(1 for e in E if set(e) & pts)
                out.append((reg, (s, len(pts), Etouch, tuple(deg[v] for v in p + q + r),
                                  tuple(k_of((x,)) for x in (p, q, r)), n, E, (p, q, r))))
    return out


def report(st, surv):
    print(dict(st))
    for reg in ('I', 'II', 'III', 'IV'):
        L = surv[reg]; print(f"regime {reg}: {len(L)} survivors")
        print("   (s, N, E) counts:", sorted(collections.Counter(x[:3] for x in L).items()))
        print("   single-pair k patterns:", sorted(collections.Counter(tuple(sorted(x[4])) for x in L).items()))
        for x in L[:3]: print("   example", x)


def main():
    cl = pickle.load(open(PKL, 'rb')) if PKL else fv.enumerate_classes()
    st = collections.Counter(); surv = collections.defaultdict(list)
    for n, E in cl:
        if n > NMAX: continue
        a = alpha(n, E); s = 3 * n + len(E) - 9 * (n - a); reg = regime(s)
        if reg is None: continue
        st['classes ' + reg] += 1
        for reg_, x in search(n, E, a, s): surv[reg_].append(x)
    report(st, surv)


if __name__ == "__main__":
    main()
