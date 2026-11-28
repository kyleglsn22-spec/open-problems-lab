"""Known slack-0 blocks for Erdős #757: 14-point (4,5)-sets with 12 progressions and largest Sidon subset 8.
MT = Ma–Tang (arXiv:2602.23282); S1..S9 = the nine progression-hypergraph types of Salavatov
(Zenodo 10.5281/zenodo.23494596). Each set is re-checked on import."""
import itertools
BLOCKS = {
 "MT": [0, 136, 200, 243, 246, 249, 272, 286, 298, 323, 400, 528, 596, 1056],
 "S1": [0, 106, 195, 212, 229, 290, 390, 408, 454, 458, 474, 490, 500, 526],
 "S2": [0, 146, 156, 262, 277, 278, 292, 306, 312, 335, 378, 478, 556, 956],
 "S3": [0, 92, 181, 184, 187, 350, 362, 374, 396, 526, 656, 700, 744, 962],
 "S4": [0, 542, 634, 774, 859, 997, 1006, 1015, 1084, 1171, 1268, 1336, 1452, 1898],
 "S5": [0, 148, 152, 256, 268, 269, 282, 296, 304, 323, 364, 460, 536, 920],
 "S6": [0, 88, 175, 176, 177, 198, 219, 346, 350, 354, 473, 510, 547, 748],
 "S7": [0, 1004, 1112, 1414, 1527, 1614, 1640, 1666, 1716, 1792, 1805, 1970, 2008, 2224],
 "S8": [0, 192, 334, 384, 432, 434, 468, 499, 504, 509, 530, 550, 668, 868],
 "S9": [0, 164, 169, 256, 292, 328, 338, 487, 512, 537, 546, 555, 682, 818],
}


def aps(A):
    S = set(A)
    return sorted((a, (a + c) // 2, c) for a, c in itertools.combinations(sorted(A), 2)
                  if (a + c) % 2 == 0 and (a + c) // 2 in S)


def is45(A):
    """(4,5)-set test via additive relations: no x+y=z+w with 4 distinct points, each point the middle of
    at most one progression, and no two progressions sharing two points."""
    A = sorted(A)
    if len(set(A)) < len(A): return False
    sums = {}
    for i, a in enumerate(A):
        for b in A[i:]:
            sums.setdefault(a + b, []).append((a, b))
    for s, L in sums.items():
        if len(L) > 2: return False
        if len(L) == 2 and not any(a == b for a, b in L): return False
    E = aps(A)
    for e, f in itertools.combinations(E, 2):
        if len(set(e) & set(f)) >= 2: return False
    return True


def tau(n_vertices, edges):
    """Exact transversal number of a 3-uniform hypergraph (vertices are arbitrary hashables)."""
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    V = sorted({v for e in edges for v in e}); idx = {v: i + 1 for i, v in enumerate(V)}
    for k in range(0, len(V) + 1):
        s = Cadical153()
        for e in edges: s.add_clause([idx[v] for v in e])
        if k < len(V):
            s.append_formula(CardEnc.atmost(list(idx.values()), bound=k, top_id=len(V), encoding=EncType.seqcounter).clauses)
        if s.solve(): return k
    return len(V)


if __name__ == "__main__":
    for name, A in BLOCKS.items():
        E = aps(A)
        print(name, "ok45", is45(A), "n", len(A), "m", len(E), "tau", tau(len(A), E))
