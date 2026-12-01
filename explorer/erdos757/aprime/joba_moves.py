"""Idea-seat on-call 36, census V1-V3 of valid MIX moves.
Mixed graph M: vertex set V, edges of size 3, 2, 1 (multiset). Weight W(M) = 3|V| + m3 + 3 m2 + 6 m1.
A move is a pair of disjoint vertex sets (D, S): delete D (put into the transversal), shrink S (declare out of it).
The result R keeps the edges missing D, with S removed from them; it is allowed only if no edge becomes empty.
The final state and so the weight drop W(M) - W(R) do not depend on the order of the operations.
The move is VALID if W(M) - W(R) >= 9|D|; then MIX for R implies MIX for M.  depth(M) = least |D| + |S| of a valid
move (searched up to LMAX).  V1: histogram of depth.  V2: list of classes with no valid move up to LMAX.
V3: control on non-members (F7 configuration, Q8-containing near-tight classes of negative slack).
usage: python3 joba_moves.py CLASSES_PKL NMAX LMAX
CLASSES_PKL is the list written by `python3 make_classes_pkl.py 12 classes_12.pkl` (all connected Q8-free members
of C up to 12 points, 118,969 classes; not in git, about 55 minutes). The committed log used NMAX = 11, LMAX = 6."""
import collections, itertools, pickle, random, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import alpha
from joba_cuts import all_classes
WT = {3: 1, 2: 3, 1: 6}


def weight(nv, E): return 3 * nv + sum(WT[len(e)] for e in E)


def depth(V, E, lmax):
    """least |D|+|S| of a valid move, and one witness; None if none up to lmax."""
    V = list(V); W0 = weight(len(V), E)
    inc = {v: [i for i, e in enumerate(E) if v in e] for v in V}
    for j in range(1, lmax + 1):
        for U in itertools.combinations(V, j):
            touched = sorted({i for v in U for i in inc[v]})
            for kD in range(j + 1):
                for D in itertools.combinations(U, kD):
                    Ds = set(D); Ss = set(U) - Ds
                    # weight change only on touched edges and on the j vertices
                    dW = 3 * j; bad = False
                    for i in touched:
                        e = E[i]
                        if Ds & set(e): dW += WT[len(e)]; continue
                        r = len(set(e) - Ss)
                        if r == 0: bad = True; break
                        dW += WT[len(e)] - WT[r]
                    if bad: continue
                    if dW >= 9 * kD: return j, (tuple(sorted(D)), tuple(sorted(Ss)), dW)
    return None


def mixed_from(n, E, I):
    V = [v for v in range(n) if v not in I]
    return V, [tuple(v for v in e if v not in I) for e in E]


def main():
    NMAX, LMAX = int(sys.argv[2]), int(sys.argv[3]); random.seed(1)
    V1 = collections.Counter(); wit = collections.Counter(); prim = []
    for n, E in pickle.load(open(sys.argv[1], 'rb')):
        if n > NMAX: continue
        r = depth(range(n), list(E), LMAX)
        s = 3 * n + len(E) - 9 * (n - alpha(n, list(E)))
        if r is None: V1[('pure', n, 'no valid move <=', LMAX)] += 1; prim.append(('pure', n, s, E)); continue
        V1[('pure', 'depth', r[0])] += 1
        wit[('pure', 'depth', r[0], '|D|', len(r[1][0]), '|S|', len(r[1][1]))] += 1
    print("V1 small pure classes:"); [print("   ", k, v) for k, v in sorted(V1.items(), key=str)]
    print("witness shapes:"); [print("   ", k, v) for k, v in sorted(wit.items(), key=str)]
    V1b = collections.Counter(); sample = []
    for n, E, s, q8 in all_classes():
        E = list(E)
        if q8: continue
        if s == 0 or random.random() < 0.02:
            r = depth(range(n), E, LMAX if n <= 14 else min(LMAX, 4))
            lab = 'block' if s == 0 and n == 14 else f'near-tight s={s}'
            if r is None: V1b[(lab, n, 'no valid move')] += 1; prim.append((lab, n, s, E))
            else: V1b[(lab, n, 'depth', r[0], 'D,S sizes', (len(r[1][0]), len(r[1][1])))] += 1
            # H/I samples
            if n <= 14:
                for _ in range(3):
                    I = set()
                    for v in random.sample(range(n), 2):
                        if not any(set(e) <= I | {v} for e in E): I.add(v)
                    Vm, Em = mixed_from(n, E, I)
                    r2 = depth(Vm, Em, LMAX)
                    V1b[(lab + ' /I', n, '|I|', len(I), 'depth', r2[0] if r2 else None)] += 1
    print("V1 near-tight (blocks all, others 2% sample; cap 4 above 14 points):"); [print("   ", k, v) for k, v in sorted(V1b.items(), key=str)]
    print("V2 primitives (no valid move up to the cap):"); [print("   ", p) for p in prim[:40]]
    print("   total", len(prim))
    # V3
    F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
    print("V3 F7 configuration: depth", depth(range(7), F7, 7))
    c = collections.Counter()
    for n, E, s, q8 in all_classes():
        if q8 and s < 0:
            r = depth(range(n), list(E), min(LMAX, 4)); c[(n, s, 'depth', r[0] if r else None)] += 1
    print("V3 Q8-containing near-tight classes with negative slack:", sorted(c.items(), key=str))


if __name__ == '__main__':
    main()
