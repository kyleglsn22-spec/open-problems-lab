"""REPLACE for the collinear-door stars (S-b) at piece slack 5 (GAD.md §G9): is there a gadget that can stand in
for the 11 points of B - {d1, d2, d3}?

Setting. L contains a block B, met by the rest of L only at the doors D = {d1, d2, d3}. The doors form an edge of B,
and each door has degree 2 in B. The B side costs the rest of L exactly
    4 extra points if at least two doors are in the transversal, 5 if exactly one door is.
(No transversal avoids all three doors, because of the door edge.) The weight of the B side is
W = 3*11 + 11 = 44, so W - 9*4 = 8.

A gadget G on D + P new points (door edge excluded) must satisfy all of the following.
- It has the same profile with base b: b new points if two or three doors are in T, and b + 1 if one is.
- 3P + e(G) - 9b <= 8, and P <= 10, so that L' = A + G is smaller than L.
- Each G-edge has at most one door (linearity against the door edge).
- e_G[S] <= |S - D| for every S. This is exactly what sparsity of L' needs against an arbitrary sparse A, because
  phi_B(D') = -|D'| for all 13 block/edge cases.
- G plus the door edge is F7-free and Q8-free.
Then s(L') <= s(L) and |L'| < |L| with the same forced points, which contradicts the minimality of the F3
counterexample. The converse direction is not claimed: copies of F7/Q8 that cross the doors are not analysed here,
so a gadget found here would still need that check.

Write the gadget as F (its door-free edges) plus, for each door k, a set M_k of pairs (its edges minus the door).
Then:
- tau(F) = b;
- tau(F + M_k) = b for each k;
- tau(F + M_j + M_k) = b + 1 for each pair j, k.
So every M_k is nonempty.

Case analysis (P = |new points| <= 10; smaller P are covered by sb_gadget runs, recorded in GAD.md §G10).
- b = 1: e >= |F| + 3 >= 4, so 3P <= 17 - 4 and P <= 4. b = 2: e >= 2 + 3, so P <= 7.
  b = 3, P <= 8: all by CP-SAT (conjb_sb_gadget.py, results/conjb_sb_gadget.log; no gadget).
- b = 3, P = 10: e <= 35 - 30 = 5. But |F| >= 3, since tau(F) = 3, and sum |M_k| >= 3. Impossible.
- b = 3, P = 9: e <= 8, |F| <= 5, sum |M_k| in [3, 8 - |F|]. Exhaustive below.
- b = 4, P = 10: e <= 10 (sparsity with S = everything) and |F| <= 7. A' on F (a member of Q on at most 10 points,
  with e_F <= p_F - 2) gives 36 <= 3p_F + e_F <= 4p_F - 2, so p_F = 10 and |F| >= 6. Exhaustive below.
- b >= 5 with P <= 10: A' on F gives 9b <= 3P + e_F <= 4P - 2 <= 38. Impossible.
- b = 4, P <= 9: A' on F gives 36 <= 4P - 2, so P >= 10. Impossible.
The main run also repeats every smaller case (the CP-SAT ones) with the same exhaustive method.
usage: python3 conjb_sb_replace.py
"""
import itertools, sys, os
import networkx as nx
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_f7, has_q8

F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]


def tau_masks(nv, edges):
    """Least size of a vertex set (bitmask over nv points) meeting every edge (given as bitmasks)."""
    best = nv
    for X in range(1 << nv):
        c = bin(X).count("1")
        if c < best and all(X & e for e in edges): best = c
    return best


def in_Q(nv, E):
    h = H(nv)
    for e in E:
        if not (h.linear_ok(e) and h.sparse_ok(e)): return False
        h.add(e)
    return not has_f7(h) and not has_q8(h)


def f_classes(P, emax, b):
    """All F up to isomorphism: 3-graphs on P labelled points (isolated points allowed), at most emax edges, in Q,
    with tau(F) = b."""
    T = list(itertools.combinations(range(P), 3)); out = []; seen = {}

    def key(E):
        G = nx.Graph()
        for v in range(P): G.add_node(v, t=0)
        for i, e in enumerate(E):
            G.add_node(("e", i), t=1)
            for v in e: G.add_edge(v, ("e", i))
        return G

    def canon_new(E):
        G = key(E); hsh = (len(E), nx.weisfeiler_lehman_graph_hash(G, node_attr="t", iterations=4))
        for G2 in seen.get(hsh, []):
            if nx.is_isomorphic(G, G2, node_match=lambda a, c: a["t"] == c["t"]): return False
        seen.setdefault(hsh, []).append(G); return True

    level = [()]
    for k in range(1, emax + 1):
        nxt = []
        for E in level:
            for f in T:
                if f in E: continue
                E2 = tuple(sorted(E + (f,)))
                if not in_Q(P, list(E2)): continue
                if canon_new(E2): nxt.append(E2)
        for E in nxt:
            if tau_masks(P, [sum(1 << v for v in e) for e in E]) == b: out.append(E)
        level = nxt
    return out


def local_ok(P, F, M):
    """G + door edge: linear, e_G[S] <= |S - D|, F7/Q8-free. Doors are points P, P+1, P+2."""
    D = (P, P + 1, P + 2)
    E = [tuple(e) for e in F] + [tuple(sorted(p + (D[k],))) for k in range(3) for p in M[k]] + [D]
    h = H(P + 3)
    for e in E:
        if not h.linear_ok(e): return False
        h.add(e)
    if has_f7(h) or has_q8(h): return False
    G = E[:-1]
    pts = list(range(P + 3))
    for r in range(2, P + 4):
        for S in itertools.combinations(pts, r):
            Ss = set(S); eg = sum(1 for e in G if set(e) <= Ss)
            if eg > len(Ss - set(D)): return False
    return True


def search(P, b, emax_total):
    Fs = f_classes(P, emax_total - 3, b)
    pairs = list(itertools.combinations(range(P), 2))
    found = []; tested = 0; profile_ok = 0
    for F in Fs:
        Fm = [sum(1 << v for v in e) for e in F]
        fset = [set(e) for e in F]
        okp = [p for p in pairs if not any(set(p) <= e for e in fset)]
        budget = emax_total - len(F)
        pm = {p: (1 << p[0]) | (1 << p[1]) for p in okp}
        # each M_k: nonempty set of pairwise disjoint pairs; pairs across doors distinct
        def msets(maxsize):
            for r in range(1, maxsize + 1):
                for S in itertools.combinations(okp, r):
                    if len(set(x for p in S for x in p)) == 2 * r: yield S
        cache = {}
        def tau_with(extra):
            key = tuple(sorted(extra))
            if key not in cache: cache[key] = tau_masks(P, Fm + [pm[p] for p in key])
            return cache[key]
        cand = [S for S in msets(budget - 2) if tau_with(S) == b]
        for M1, M2, M3 in itertools.combinations_with_replacement(cand, 3):
            if len(M1) + len(M2) + len(M3) > budget: continue
            allp = M1 + M2 + M3
            if len(set(allp)) < len(allp): continue
            tested += 1
            if tau_with(M1 + M2) != b + 1 or tau_with(M1 + M3) != b + 1 or tau_with(M2 + M3) != b + 1: continue
            # every new point must be used
            if len(set(x for e in F for x in e) | set(x for p in allp for x in p)) < P: continue
            if 3 * P + len(F) + len(allp) - 9 * b > 8: continue
            profile_ok += 1
            if local_ok(P, F, (M1, M2, M3)): found.append((F, (M1, M2, M3)))
    return len(Fs), tested, profile_ok, found


if __name__ == "__main__":
    # every case left open by the hand bounds; edge cap e <= min(value bound, P) (sparsity on all points)
    cases = [(P, b) for b in (1, 2, 3) for P in range(1, 10)] + [(10, 4)]
    for P, b in cases:
        emax = min(8 + 9 * b - 3 * P, P)
        if emax < b + 3: continue  # e >= |F| + 3 >= b + 3
        nF, tested, pok, found = search(P, b, emax)
        print(f"P = {P}, b = {b}: F classes {nF}, door-pair triples tested {tested}, right profile and value {pok}, "
              f"gadgets {len(found)}", flush=True)
        for g in found[:10]: print("  GADGET", g)
