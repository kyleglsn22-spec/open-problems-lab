"""On-call 21 request 4: least-slack gadgets for the regime (I) profile of (B1) pieces.

A gadget is a 3-graph G on at most NMAX points (disconnected and isolated points allowed) with three marked pairs
P1, P2, P3 (shape: how the pairs overlap). Profile: k(U) = least extra points a transversal of G needs to meet every
pair in U, for each set U of pairs. Regime (I) profile: k = 0 for one pair, 1 for two pairs, 1 for all three.
G must be linear, F7-free, Q8-free, and obey SP: every point set S with e(S) >= 1 has e(S) <= |S| - max(2, t(S)),
where t(S) = number of marked pairs inside S (no pair may lie inside an edge). Records the least slack
3n + m - 9 tau per shape, with examples.
usage: python3 conjb_gadgets.py NMAX   (NMAX = 8)
"""
import itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8
NMAX = int(sys.argv[1])
SHAPES = {'N6 disjoint': [(0, 1), (2, 3), (4, 5)], 'N5 two share': [(0, 1), (0, 2), (3, 4)],
          'N4 star': [(0, 1), (0, 2), (0, 3)], 'N3 triangle': [(0, 1), (1, 2), (0, 2)]}
TARGET = {1: 0, 2: 1, 3: 1}


def profile(n, E, P):
    em = [sum(1 << v for v in e) for e in E]
    trans = [T for T in range(1 << n) if all(T & m for m in em)]
    sz = {T: bin(T).count('1') for T in trans}; tau = min(sz.values()); prof = {}
    for r in (1, 2, 3):
        for U in itertools.combinations(P, r):
            pm = [(1 << a) | (1 << b) for a, b in U]
            k = min(sz[T] for T in trans if all(T & m for m in pm)) - tau
            prof[(r, U)] = k
    return tau, prof


def ok_sparse(n, E, P):
    for r in range(3, n + 1):
        for S in itertools.combinations(range(n), r):
            Ss = set(S); e = sum(1 for f in E if set(f) <= Ss)
            if e == 0: continue
            t = sum(1 for a, b in P if a in Ss and b in Ss)
            if e > r - max(2, t): return False
    return True


def main():
    for name, P in SHAPES.items():
        N = max(max(p) for p in P) + 1; best = None; ex = []
        pairset = {frozenset(p) for p in P}
        for n in range(N, NMAX + 1):
            triples = [t for t in itertools.combinations(range(n), 3)
                       if not any(frozenset(q) in pairset for q in itertools.combinations(t, 2))]
            # linear families, DFS; slack = 3n + m - 9 tau, so search all sizes up to the sparse bound n - 2
            def dfs(i, E, used):
                nonlocal best, ex
                if E:
                    tau, prof = profile(n, E, P)
                    if all(v == TARGET[r] for (r, U), v in prof.items()):
                        s = 3 * n + len(E) - 9 * tau
                        if (best is None or s <= best):
                            h = H(n)
                            for e in E: h.add(e)
                            if not has_f7(h) and not has_q8(h) and ok_sparse(n, E, P):
                                if best is None or s < best: best, ex = s, []
                                if len(ex) < 3: ex.append((n, tuple(E)))
                if len(E) >= n - 2: return
                for j in range(i, len(triples)):
                    t = triples[j]; pr = [frozenset(q) for q in itertools.combinations(t, 2)]
                    if any(q in used for q in pr): continue
                    dfs(j + 1, E + [t], used | set(pr))
            dfs(0, [], frozenset())
        print(f"{name}: pairs {P}, least slack {best}, examples {ex}")


if __name__ == "__main__":
    main()
