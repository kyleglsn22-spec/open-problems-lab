"""Job (a), idea-seat on-call 29 requests D1-D3 (Lemma CUT2 checks).

For every near-tight class with slack <= 2 and every nontrivial 2-edge cut (V = A + B, both sides containing an edge,
exactly the two edges h1, h2 meeting both sides):
D1  standard type (each h_i has one point p_i on side K and a pair P_i on side R): s(K), s(R), t = tau(H) - tau(K) -
    tau(R) (so s(H) = s(K) + s(R) + 2 - 9t), whether every point of P1 + P2 is forced in R, whether p1 = p2, whether
    p1 and p2 lie in a common minimum transversal of K.
D2  other types: mixed (one edge 1+2, the other 2+1): counts by slack, and (s(A), s(B), t).
D3  atoms (no cut vertex, no nontrivial cut with <= 2 edges): least nontrivial cut size; which cells occur.
usage: python3 joba_cuts2.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha, indep_at_least
from joba_cuts import all_classes, edge_components


def sub(pts, E):
    idx = {v: i for i, v in enumerate(pts)}
    return len(pts), [tuple(idx[v] for v in e) for e in E if set(e) <= set(pts)], idx


def tau(pts, E, req=()):
    k, Es, idx = sub(pts, E)
    Es = Es + [tuple(idx[v] for v in r) for r in req]
    a = k
    while not indep_at_least(k, Es, a): a -= 1
    return k - a


def slack(pts, E):
    k, Es, _ = sub(pts, E); return 3 * k + len(Es) - 9 * (k - alpha(k, Es))


def bipartitions(n, E, F, ncross=2):
    rest = [e for e in E if e not in F]
    comps = edge_components(n, rest)
    if len(comps) < 2: return
    iso_pts = [v for v in range(n) if not any(v in c for c in comps)]
    seen = set()
    for r in range(1, len(comps)):
        for S in itertools.combinations(range(len(comps)), r):
            A0 = set().union(*(comps[i] for i in S))
            for mask in range(1 << len(iso_pts)):
                A = A0 | {iso_pts[j] for j in range(len(iso_pts)) if (mask >> j) & 1}
                key = frozenset(A) if 0 in A else frozenset(set(range(n)) - A)
                if key in seen: continue
                seen.add(key)
                cross = [e for e in E if set(e) & A and set(e) - A]
                if len(cross) == ncross: yield A, set(range(n)) - A, cross


def main():
    d1 = collections.Counter(); d2 = collections.Counter(); atoms = collections.Counter(); ex = {}
    for n, E, s, q8 in all_classes():
        if s > 2: continue
        any2 = False
        for F in itertools.combinations(E, 2):
            for A, B, cross in bipartitions(n, E, F):
                any2 = True
                pat = tuple(len(set(e) & A) for e in cross)
                tH = n - alpha(n, list(E))
                if pat in ((1, 1), (2, 2)):
                    K, R = (A, B) if pat == (1, 1) else (B, A)
                    K, R = sorted(K), sorted(R)
                    p = [list(set(e) & set(K))[0] for e in cross]; P = [tuple(sorted(set(e) & set(R))) for e in cross]
                    tK, tR = tau(K, E), tau(R, E); t = tH - tK - tR
                    forced = all(tau(R, E, [(x,)]) > tR for x in set(P[0]) | set(P[1]))
                    same = p[0] == p[1]
                    together = (not same) and tau(K, E, [(p[0],), (p[1],)]) == tK
                    key = (s, q8, 'standard', 'p1=p2' if same else 'p1!=p2', slack(K, E), slack(R, E), t, forced, together)
                    d1[key] += 1; ex.setdefault(key, (n, E, K, R))
                else:
                    t = tH - tau(sorted(A), E) - tau(sorted(B), E)
                    key = (s, q8, 'mixed', slack(sorted(A), E), slack(sorted(B), E), t)
                    d2[key] += 1; ex.setdefault(key, (n, E, sorted(A), sorted(B)))
        if not any2:
            least = None
            for c in (3, 4, 5):
                if any(len(edge_components(n, [e for e in E if e not in F])) >= 2 for F in itertools.combinations(E, c)):
                    least = c; break
            atoms[(n, len(E), s, q8, least)] += 1
    print("D1 standard 2-cuts: (slack H, Q8, type, p1=p2?, s(K), s(R), t, P1+P2 forced in R, p1,p2 co-optimal in K) -> count")
    for k, v in sorted(d1.items(), key=str): print("   ", k, v)
    print("D2 mixed 2-cuts: (slack H, Q8, 'mixed', s(A), s(B), t) -> count")
    for k, v in sorted(d2.items(), key=str): print("   ", k, v, "e.g.", ex[k][:2] if v < 3 else '')
    print("D3 atoms: (n, m, slack, Q8, least nontrivial cut size) -> count")
    for k, v in sorted(atoms.items(), key=str): print("   ", k, v)


if __name__ == '__main__':
    main()
