"""Can the gadgets of the EDGE3 hub-degree-0 residues be swapped for smaller ones? (757-64, ATOM3C.md §7, data)

usage: python3 atom3c_gadget.py
1. Residue (i): H = M' + G with G = x1,x2,x3,y,k1,k2,k3 and edges x1x2a, x1P1, x2P2, x3P3, pencils k_i y x_i, g = k1k2k3
   (7 points, 8 edges, slack 29, raises tau by 4). Given which of {a, P1, P2, P3} a transversal of M' meets, G costs
   4 (no pair met), 3 (some pair met) or 2 (a and all three pairs met). Search every linear gadget on p <= 6 new points
   (edges: three new points, a pair P_i plus one new point, or a plus two new points), with 3p + q <= 29, whose costs
   are at least 4 / 3 / 2 in the same cases.
2. All residues: the pencil part (y, k1, k2, k3; 4 points, 4 edges, slack 16) costs 2 when at most one x is chosen and
   1 otherwise. Search every linear gadget on p <= 3 new points over x1, x2, x3 (optionally the edge x1x2x3) with
   3p + q <= 16 and costs at least 2 / 1.
Q-membership is ignored, so a hit would only be a candidate; a miss is a clean negative.
"""
import itertools, sys

PAIRS = ('P1', 'P2', 'P3'); ATT = ('a',) + PAIRS


def pts(e):
    out = set()
    for x in e: out |= {x + 'u', x + 'v'} if x in PAIRS else {x}
    return out


def need_i(S):
    if not any(x in S for x in PAIRS): return 4
    return 2 if set(S) == set(ATT) else 3


def search_i(p):
    cands = [frozenset(t) for t in itertools.combinations(range(p), 3)]
    cands += [frozenset([i, P]) for i in range(p) for P in PAIRS]
    cands += [frozenset(t + ('a',)) for t in itertools.combinations(range(p), 2)]
    subsets = [frozenset(c) for r in range(5) for c in itertools.combinations(ATT, r)]
    qmax = 29 - 3 * p; hits = []

    def cost(E, S):
        rem = [e for e in E if not (e & S)]
        for k in range(p + 1):
            for C in itertools.combinations(range(p), k):
                if all(e & set(C) for e in rem): return k
        return 99

    def dfs(start, E, P):
        if E and all(any(x in e for e in E) for x in PAIRS) and all(any(i in e for e in E) for i in range(p)):
            if all(cost(E, S) >= need_i(S) for S in subsets): hits.append(list(E))
        if len(E) >= qmax: return
        for j in range(start, len(cands)):
            pe = pts(cands[j])
            if any(len(pe & q) >= 2 for q in P): continue
            dfs(j + 1, E + [cands[j]], P + [pe])
    dfs(0, [], [])
    return hits


def search_pencil(p):
    X = ['x1', 'x2', 'x3']; W = list(range(p)); V = W + X
    cands = [frozenset(t) for t in itertools.combinations(V, 3) if any(v in W for v in t)] + [frozenset(X)]
    hits = []
    for q in range(1, 16 - 3 * p + 1):
        for E in itertools.combinations(cands, q):
            if any(len(a & b) >= 2 for a, b in itertools.combinations(E, 2)): continue

            def cost(S):
                rem = [e for e in E if not e & S]
                for k in range(p + 1):
                    for C in itertools.combinations(W, k):
                        if all(e & set(C) for e in rem): return k
                return 99
            if all(cost(set(S)) >= (2 if len(S) <= 1 else 1) for r in range(4) for S in itertools.combinations(X, r)):
                hits.append(E)
    return hits


if __name__ == "__main__":
    for p in (4, 5, 6):
        print("residue (i) gadget, p =", p, "new points: hits =", len(search_i(p)), flush=True)
    for p in (1, 2, 3):
        print("pencil gadget, p =", p, "new points: hits =", len(search_pencil(p)), flush=True)
