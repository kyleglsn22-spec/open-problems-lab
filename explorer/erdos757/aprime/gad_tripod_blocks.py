"""GAD slack 5 via the tripod (idea seat): finite check over the nine blocks.

Tripod: R++ = R + z1, z2, z3 + edges z_i P_i (i = 1, 2, 3) + z1 z2 z3. In regime (I), tau(R++) = tau(R) + 2, so
s(R++) = s(R) - 5, and for N >= 5 (with Lemma SP) R++ is in Q. At s(R) = 5, R++ is connected with slack 0, so it is a
14-point block B in which z1 z2 z3 is an edge whose three points have degree 2. This script lists, for every block B
and every such edge, the 11-point graph R = B - {z1, z2, z3} with pairs P_i = the link pair of z_i (its other edge
minus z_i), and tests: N = |P1 u P2 u P3|, no pair inside an edge of R, and the regime-(I) profile on R (each pair
meets some minimum transversal, none meets two pairs, some (tau+1)-transversal meets all three). Also sanity-checks
that tau(B) = tau(R) + 2 whenever the profile holds.
usage: python3 gad_tripod_blocks.py
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, '..', 'slack'))
from blocks import BLOCKS, aps


def trans_sizes(n, E):
    em = [sum(1 << v for v in e) for e in E]
    return {T: bin(T).count('1') for T in range(1 << n) if all(T & m for m in em)}


def main():
    tot = {}; edges_checked = 0
    for name, A in BLOCKS.items():
        idx = {a: i for i, a in enumerate(sorted(A))}
        E = [tuple(idx[x] for x in e) for e in aps(A)]
        n = 14
        deg = [sum(1 for e in E if v in e) for v in range(n)]
        tB = min(trans_sizes(n, E).values())
        for g in E:
            if any(deg[v] != 2 for v in g): continue
            edges_checked += 1
            Z = set(g)
            P = []
            for z in g:
                (o,) = [e for e in E if z in e and e != g]
                P.append(tuple(x for x in o if x != z))
            keep = [v for v in range(n) if v not in Z]; rl = {v: i for i, v in enumerate(keep)}
            R = [tuple(rl[x] for x in e) for e in E if not (set(e) & Z)]
            P = [tuple(rl[x] for x in p) for p in P]
            m = len(keep)
            Nv = len(set().union(*map(set, P)))
            distinct = len({frozenset(p) for p in P}) == 3
            inside = any(set(p) <= set(e) for p in P for e in R)
            ts = trans_sizes(m, R); t = min(ts.values())
            pm = [(1 << x) | (1 << y) for x, y in P]
            MT = [T for T, s in ts.items() if s == t]
            c1 = all(any(T & q for T in MT) for q in pm)
            c2 = not any(sum(1 for q in pm if T & q) >= 2 for T in MT)
            c3 = any(s == t + 1 and all(T & q for q in pm) for T, s in ts.items())
            key = (Nv, distinct, inside, c1, c2, c3)
            tot[key] = tot.get(key, 0) + 1
            if c1 and c2 and c3:
                print(f"PROFILE OK: block {name}, edge {g}, N {Nv}, tau(R) {t}, tau(B) {tB}")
            print(f"{name}: edge {g} N={Nv} distinct={distinct} pair-in-edge={inside} "
                  f"each-pair-in-MT={c1} no-MT-meets-two={c2} A3={c3} tau(R)={t} tau(B)={tB}")
    print(f"edges with three degree-2 points: {edges_checked}")
    print("tallies (N, distinct, pair inside edge, each pair in some MT, no MT meets two, A3 exists):")
    for k, v in sorted(tot.items()): print(f"  {k}: {v}")


if __name__ == "__main__":
    main()
