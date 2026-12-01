"""GAD, cases N = 6 (three disjoint pairs) and N = 5 (two pairs share a point), slack s = 4: finite check over the
nine blocks.

If a regime-(I) piece R with three disjoint pairs has s(R) = 4 and every two-pair join R + w + {w P_i, w P_j}
lies in Q, then each join has slack 0, so (by T*) every component of each join is a block, and the three pairs
lie in one 13-point graph G = B - w with B a block and w a degree-2 point of B (see GAD.md). For N = 5 the
same holds with the two joins on disjoint pairs. This script lists, for every block B and degree-2 point w of B
(edges w P1, w P2), every pair P3 of G = B - w not inside an edge, either disjoint from P1 and P2 (N = 6) or
meeting exactly one of them in one point (N = 5), such that
  (a) the regime-(I) profile holds on G: each pair meets some minimum transversal of G, no minimum
      transversal meets two pairs, and some (tau(G)+1)-transversal meets all three; and
  (b) every join of P3 with a w-pair disjoint from it (G + w Pi + w P3) has slack 0.
usage: python3 gad_s4_blocks.py
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from blocks import BLOCKS, aps


def trans_sizes(n, E):
    em = [sum(1 << v for v in e) for e in E]
    return {T: bin(T).count('1') for T in range(1 << n) if all(T & m for m in em)}


def tau(n, E):
    return min(trans_sizes(n, E).values())


def main():
    tot = {N: {'P3 tried': 0, 'profile ok': 0, 'joins slack 0': 0, 'both': 0} for N in (5, 6)}; nbw = 0
    for name, A in BLOCKS.items():
        idx = {a: i for i, a in enumerate(sorted(A))}
        E = [tuple(idx[x] for x in e) for e in aps(A)]
        n = 14
        for w in range(n):
            ew = [e for e in E if w in e]
            if len(ew) != 2: continue
            nbw += 1
            P1 = tuple(x for x in ew[0] if x != w); P2 = tuple(x for x in ew[1] if x != w)
            keep = [v for v in range(n) if v != w]; rl = {v: i for i, v in enumerate(keep)}
            G = [tuple(rl[x] for x in e) for e in E if w not in e]; m = n - 1
            p1 = tuple(rl[x] for x in P1); p2 = tuple(rl[x] for x in P2)
            ts = trans_sizes(m, G); t = min(ts.values())
            used = set(p1) | set(p2)
            for a, b in itertools.combinations(range(m), 2):
                hit = [pi for pi in (p1, p2) if a in pi or b in pi]
                if (a in used and b in used) or len(hit) > 1: continue
                if any(a in e and b in e for e in G): continue
                N = 5 if hit else 6
                tot[N]['P3 tried'] += 1
                P = [p1, p2, (a, b)]; pm = [(1 << x) | (1 << y) for x, y in P]
                MT = [T for T, s in ts.items() if s == t]
                prof = (all(any(T & q for T in MT) for q in pm)
                        and not any(sum(1 for q in pm if T & q) >= 2 for T in MT)
                        and any(s == t + 1 and all(T & q for q in pm) for T, s in ts.items()))
                ok = True
                for pi in (p1, p2):
                    if pi in hit: continue
                    J = G + [(m,) + pi, (m, a, b)]
                    if 3 * (m + 1) + len(J) - 9 * tau(m + 1, J) != 0: ok = False; break
                tot[N]['profile ok'] += prof; tot[N]['joins slack 0'] += ok; tot[N]['both'] += prof and ok
                if prof and ok:
                    print('SURVIVOR N =', N, name, 'w', w, 'P1', P1, 'P2', P2, 'P3', (keep[a], keep[b]), flush=True)
    print('(block, degree-2 point) pairs:', nbw)
    for N in (6, 5): print('N =', N, tot[N])


if __name__ == '__main__':
    main()
