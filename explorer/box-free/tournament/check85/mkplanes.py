"""Write planes.txt: line bitmasks (20 per plane) of affine planes on the 16 points of AG(2,4), plane 0 = standard.
Default: standard + its 10 derived planes (critic-work/planes.py). With --widen: closure under repeated
derivation (w.r.t. any 3 parallel classes) restricted to planes sharing >= 8 lines with the standard plane.
Line order inside each plane: grouped by parallel class (5 classes x 4 lines), so class(line j) = j // 4."""
import sys, itertools, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'critic-work'))
from planes import PLANES, STD, is_plane

def classes(L):
    rem = list(L); out = []
    while rem:
        l = rem[0]; K = [m for m in rem if m == l or not (l & m)]
        assert len(K) == 4; out.append(sorted(K)); rem = [m for m in rem if m not in K]
    assert len(out) == 5
    return out

def derive(L, D):
    """Derived plane of L w.r.t. 3 parallel classes D: replace the 12 lines of those classes by the Baer-type
    blocks. Generic version: the new lines are the 4-sets S, not lines of L, such that S meets every kept
    line in at most one point and every pair inside S is joined in L by a line of a class in D, and S is
    a union-closed 'subplane' block: found by brute force over 4-subsets."""
    C = classes(L)
    keep = [l for k in range(5) if k not in D for l in C[k]]
    rem = [l for k in D for l in C[k]]
    join = {}
    for l in L:
        pts = [i for i in range(16) if l >> i & 1]
        for a, b in itertools.combinations(pts, 2): join[a, b] = l
    cls_of = {l: k for k in range(5) for l in C[k]}
    cand = []
    for S in itertools.combinations(range(16), 4):
        if any(cls_of[join[a, b]] not in D for a, b in itertools.combinations(S, 2)): continue
        m = sum(1 << i for i in S)
        if m in rem: continue
        cand.append(m)
    # choose 12 pairwise compatible blocks covering each D-pair exactly once
    need = {(a, b) for (a, b), l in join.items() if cls_of[l] in D}
    sols = []
    def rec(chosen, covered, start):
        if len(chosen) == 12:
            if len(covered) == len(need): sols.append(list(chosen))
            return
        for i in range(start, len(cand)):
            m = cand[i]; pts = [p for p in range(16) if m >> p & 1]
            pr = set(itertools.combinations(pts, 2))
            if pr & covered: continue
            rec(chosen + [m], covered | pr, i + 1)
            if len(sols) > 4: return
    rec([], set(), 0)
    out = []
    for s in sols:
        P = keep + s
        if is_plane(P): out.append(P)
    return out

def canon(L):
    return [l for K in classes(L) for l in K]

if __name__ == '__main__':
    widen = '--widen' in sys.argv
    planes = [canon(P) for P in PLANES]
    if widen:
        seen = {frozenset(P) for P in planes}; frontier = list(planes)
        while frontier:
            nxt = []
            for P in frontier:
                for D in itertools.combinations(range(5), 3):
                    for Q in derive(P, D):
                        fq = frozenset(Q)
                        if fq in seen or len(fq & frozenset(STD)) < 8: continue
                        seen.add(fq); q = canon(Q); planes.append(q); nxt.append(q)
            frontier = nxt
            print('planes so far', len(planes), file=sys.stderr)
    with open('planes.txt', 'w') as f:
        f.write(f"{len(planes)}\n")
        for P in planes: f.write(' '.join(map(str, P)) + '\n')
    print('wrote', len(planes), 'planes; shared lines with standard:',
          sorted({len(set(P) & set(STD)) for P in planes}))
