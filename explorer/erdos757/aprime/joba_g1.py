"""Idea-seat on-call 32, checks G1, G3, G4: split of atoms by their degree-2 points.

Atom = leafless near-tight Q8-free class with no bipartition (an edge on each side) having 1 or 2 crossing edges.
Pieces:  P1 an edge with three degree-2 points;  P2 (not P1) adjacent degree-2 points v, a with some D2 move
H' = H - {v,a} + g in Q;  P3 adjacent degree-2 points exist but every D2 move is blocked (record the blockers);
P4 no two degree-2 points share an edge (record n2 = #degree-2 points and the degree sequence).
G3: in the blocks, for every D2 move with H' in Q: is the 12-point H' an atom?  If not, its least cut, and where b
(third point of vab) and the fourth point (the point of {c,d,x,y} not in g) sit: same side or not, and the side
sizes/slacks.
usage: python3 joba_g1.py
"""
import collections, itertools, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from aprime_core import H, has_q8, has_f7
from joba_cuts import all_classes
from joba_cuts2 import bipartitions, slack
from joba_d2 import sparse_ok


def cuts(n, E, kmax=2):
    out = []
    for k in range(1, kmax + 1):
        for F in itertools.combinations(E, k):
            for A, B, cross in bipartitions(n, E, F, k): out.append((k, A, B))
        if out: return out
    return out


def leafless(n, E):
    d = collections.Counter(v for e in E for v in e); return all(d[v] >= 2 for v in range(n))


def d2_moves(n, E):
    """yield (v, a, b, g, fourth, status, n2, E2, idx) for every D2 move."""
    d = collections.Counter(v for e in E for v in e)
    for e in E:
        for v, a in itertools.combinations(e, 2):
            if d[v] != 2 or d[a] != 2: continue
            b = [x for x in e if x not in (v, a)][0]
            ev = [f for f in E if v in f and f != e][0]; ea = [f for f in E if a in f and f != e][0]
            cd = [x for x in ev if x != v]; xy = [x for x in ea if x != a]
            pool = sorted(set(cd) | set(xy))
            for g in itertools.combinations(pool, 3):
                if not (set(g) & set(cd) and set(g) & set(xy)): continue
                fourth = tuple(x for x in pool if x not in g)
                keep = [x for x in range(n) if x not in (v, a)]; idx = {x: i for i, x in enumerate(keep)}
                E2 = [tuple(sorted(idx[x] for x in f)) for f in E if v not in f and a not in f]
                g2 = tuple(sorted(idx[x] for x in g))
                if any(len(set(g2) & set(f)) >= 2 for f in E2):
                    yield v, a, b, g, fourth, 'linearity', None, None, idx; continue
                E2 = sorted(E2 + [g2]); n2 = n - 2; hh = H(n2)
                for f in E2: hh.add(f)
                sp, f7, q8 = sparse_ok(n2, E2), has_f7(hh), has_q8(hh)
                st = 'in Q' if sp and not f7 and not q8 else '+'.join(k for k, bad in (('sparsity', not sp), ('F7', f7), ('Q8', q8)) if bad)
                yield v, a, b, g, fourth, st, n2, E2, idx


def main():
    G1 = collections.Counter(); G3 = collections.Counter(); P4ex = {}
    for n, E, s, q8 in all_classes():
        if s > 2 or q8 or not leafless(n, E) or cuts(n, E): continue
        d = collections.Counter(v for e in E for v in e)
        lab = 'blocks' if s == 0 else f'slack {s}'
        if any(all(d[v] == 2 for v in e) for e in E):
            G1[(lab, n, 'P1')] += 1; piece = 'P1'
        else:
            piece = None
        moves = list(d2_moves(n, E)) if (piece is None or s == 0) else []
        if piece is None:
            if not moves:
                n2 = sum(1 for v in range(n) if d[v] == 2)
                ds = tuple(sorted((d[v] for v in range(n)), reverse=True))
                G1[(lab, n, 'P4', 'n2', n2, 'degrees', ds)] += 1; P4ex.setdefault((lab, n), (n, E))
            elif any(m[5] == 'in Q' for m in moves):
                G1[(lab, n, 'P2')] += 1
            else:
                G1[(lab, n, 'P3', 'blockers', tuple(sorted(collections.Counter(m[5] for m in moves).items())))] += 1
        if s == 0:
            for v, a, b, g, fourth, st, n2, E2, idx in moves:
                if st != 'in Q': continue
                c = cuts(n2, E2)
                if not leafless(n2, E2): G3[('parent has a leaf',)] += 1; continue
                if not c: G3[("H' is an atom", 's(H\')', slack(range(n2), E2))] += 1; continue
                k = c[0][0]; desc = set()
                for _, A, B in c:
                    pb = idx[b]; pf = [idx[x] for x in fourth]
                    for S, T in ((A, B), (B, A)):
                        if pb in S:
                            desc.add((len(S), slack(sorted(S), E2), len(T), slack(sorted(T), E2),
                                      'fourth with b' if all(p in S for p in pf) else 'fourth on far side' if all(p in T for p in pf) else 'fourth split'))
                G3[("H' has a cut", 'least k', k, 's(H\')', slack(range(n2), E2), 'cuts (|side of b|, s, |other|, s, fourth)', tuple(sorted(desc)))] += 1
    print("G1 atoms by piece:"); [print("   ", k, v) for k, v in sorted(G1.items(), key=str)]
    print("G3 blocks, D2 moves with H' in Q:"); [print("   ", k, v) for k, v in sorted(G3.items(), key=str)]
    print("P4 examples:"); [print("   ", k, v) for k, v in P4ex.items()]


if __name__ == '__main__':
    main()
