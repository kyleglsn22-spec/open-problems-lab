"""Bowtie shape of ATOM3B.md §4 (data for Lemma BOW). Lists every 14-point block containing a bowtie R0 = {x,r0,r3},
{x,r1,r2} with deg x = deg r1 = deg r2 = deg r3 = 2, deg r0 = 3, and the other edges at r0 being {r0,r1,k1}, {r0,r2,k2}
(so the block is K + R0 glued along the bowtie cut), with the profile of the 9-point remnant K. For each such block it
also lists the all-degree-2 edges that avoid R0, with the common point of their three other edges (pencil point).
usage: python3 atom3b_bowtie.py"""
import sys, os, itertools
A3 = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, A3); sys.path.insert(0, os.path.join(A3, '..', 'slack'))
import blocks
def trans(n, em, k): return [sum(1 << v for v in T) for T in itertools.combinations(range(n), k) if all(sum(1 << v for v in T) & m for m in em)]
def tau(n, em):
    k = 0
    while not trans(n, em, k): k += 1
    return k
SUBS = [c for r in range(1, 4) for c in itertools.combinations(range(3), r)]
def cvec(n, em, k, parts):
    fams = [trans(n, em, k + j) for j in range(4)]
    out = []
    for S in SUBS:
        for j in range(4):
            if any(all(any(T >> v & 1 for v in parts[i]) for i in S) for T in fams[j]): break
        else: j = 4
        out.append(j)
    return tuple(out)
# (1) blocks: x deg 2 with edges {x,r0,r3},{x,r1,r2}; r0 deg 3 with other edges {r0,r1,k1},{r0,r2,k2}; r3's other edge {r3,k3,k4}
for name, A in blocks.BLOCKS.items():
    if name == 'MT': continue
    A = sorted(A); idx = {x: i for i, x in enumerate(A)}
    E = [tuple(sorted(idx[x] for x in e)) for e in blocks.aps(A)]
    inc = {v: [e for e in E if v in e] for v in range(14)}
    for x in range(14):
        if len(inc[x]) != 2: continue
        for e1, e2 in itertools.permutations(inc[x]):
            for r0 in e1:
                if r0 == x: continue
                r3 = [v for v in e1 if v not in (x, r0)][0]
                r1, r2 = [v for v in e2 if v != x]
                for r1, r2 in ((r1, r2), (r2, r1)):
                    if len(inc[r0]) != 3 or len(inc[r1]) != 2 or len(inc[r2]) != 2 or len(inc[r3]) != 2: continue
                    f1 = [e for e in inc[r1] if e != e2][0]; f2 = [e for e in inc[r2] if e != e2][0]; f3 = [e for e in inc[r3] if e != e1][0]
                    if r0 not in f1 or r0 not in f2: continue
                    k1 = [v for v in f1 if v not in (r0, r1)][0]; k2 = [v for v in f2 if v not in (r0, r2)][0]
                    k3, k4 = [v for v in f3 if v != r3]
                    Rset = {x, r0, r1, r2, r3}
                    Kpts = [v for v in range(14) if v not in Rset]; kid = {v: i for i, v in enumerate(Kpts)}
                    KE = [tuple(kid[v] for v in e) for e in E if not (set(e) & Rset)]
                    em = [sum(1 << v for v in e) for e in KE]; k = tau(9, em)
                    cv = cvec(9, em, k, [(kid[k1],), (kid[k2],), (kid[k3], kid[k4])])
                    others = []
                    for g in E:
                        if set(g) & Rset or any(len(inc[v]) != 2 for v in g): continue
                        oth = [e for v in g for e in inc[v] if e != g]
                        common = set(oth[0]) & set(oth[1]) & set(oth[2])
                        others.append(([A[v] for v in g], [A[v] for v in common]))
                    print(name, 'x', A[x], 'r0..r3', [A[v] for v in (r0, r1, r2, r3)], 'K: 9 pts', len(KE), 'edges tau', k, 'slack', 27 + len(KE) - 9 * k, 'c_K', cv)
                    print('   all-degree-2 edges avoiding R0, with pencil point:', others)
