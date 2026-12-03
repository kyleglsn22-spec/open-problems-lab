"""PG(2,q) for q = 2, 3, 4 (prime or GF(4)), its collineation group PGL(3,q) (plus Frobenius for q = 4),
and the 95-one pieces of BF-9 up to symmetry.  Used by case2.py."""
import itertools

def field(q):
    if q in (2, 3, 5, 7):
        add = lambda a, b: (a + b) % q; mul = lambda a, b: (a * b) % q
        return list(range(q)), add, mul, (lambda a: a)
    if q == 4:  # GF(4) = {0,1,w,w^2} encoded 0,1,2,3 with w^2 = w + 1
        def add(a, b): return a ^ b
        log = {1: 0, 2: 1, 3: 2}; exp = [1, 2, 3]
        def mul(a, b): return 0 if a == 0 or b == 0 else exp[(log[a] + log[b]) % 3]
        frob = lambda a: mul(a, a)
        return [0, 1, 2, 3], add, mul, frob
    raise ValueError(q)

def plane(q):
    F, add, mul, frob = field(q)
    pts = []
    for v in itertools.product(F, repeat=3):
        if any(v):
            first = next(x for x in v if x)
            if first == 1: pts.append(v)
    idx = {p: i for i, p in enumerate(pts)}
    def dot(a, b):
        s = 0
        for x, y in zip(a, b): s = add(s, mul(x, y))
        return s
    lines = [frozenset(i for i, p in enumerate(pts) if dot(p, l) == 0) for l in pts]
    return pts, idx, lines, (F, add, mul, frob)

def normalize(v, F, mul):
    first = next(x for x in v if x)
    inv = next(c for c in F if mul(c, first) == 1)
    return tuple(mul(inv, x) for x in v)

def group(q):
    """All collineations as point permutations (PGL(3,q), and Frobenius twists for q = 4)."""
    pts, idx, lines, (F, add, mul, frob) = plane(q)
    perms = set()
    for m in itertools.product(F, repeat=9):
        M = [m[0:3], m[3:6], m[6:9]]
        imgs = []
        ok = True
        for p in pts:
            v = tuple(_lin(M, p, add, mul))
            if not any(v): ok = False; break
            imgs.append(idx[normalize(v, F, mul)])
        if ok and len(set(imgs)) == len(pts):
            perms.add(tuple(imgs))
    if q == 4:
        fr = tuple(idx[normalize(tuple(frob(x) for x in p), F, mul)] for p in pts)
        perms |= {tuple(fr[g[i]] for i in range(len(pts))) for g in list(perms)}
    return pts, lines, sorted(perms)

def _lin(M, p, add, mul):
    out = []
    for row in M:
        s = 0
        for a, b in zip(row, p): s = add(s, mul(a, b))
        out.append(s)
    return out

def line_perm(g, lines):
    pos = {l: i for i, l in enumerate(lines)}
    return [pos[frozenset(g[p] for p in l)] for l in lines]

def pieces(q):
    """Representatives of 95-one pieces up to collineations: list of (name, matrix rows=points, cols=lines)."""
    pts, lines, G = group(q)
    n = len(pts)
    out = []
    # anti-flag: P not on l
    P = 0; l = next(j for j, L in enumerate(lines) if P not in L)
    R = [i for i in range(n) if i != P]; C = [j for j in range(n) if j != l]
    out.append(('antiflag', [[1 if R[a] in lines[C[b]] else 0 for b in range(n - 1)] for a in range(n - 1)]))
    # flag P on l, then one incidence removed: orbits of the flag stabiliser on incidences
    l = next(j for j, L in enumerate(lines) if P in L)
    stab = [g for g in G if g[P] == P and line_perm(g, lines)[l] == l]
    inc = [(p, m) for m in range(n) if m != l for p in lines[m] if p != P]
    seen = set(); orbits = []
    for pm in inc:
        if pm in seen: continue
        orb = set()
        for g in stab:
            lp = line_perm(g, lines)
            orb.add((g[pm[0]], lp[pm[1]]))
        seen |= orb; orbits.append(pm)
    for (p, m) in orbits:
        kind = ('p_on_l' if p in lines[l] else 'p_off_l') + ('_m_thru_P' if P in lines[m] else '_m_not_thru_P')
        M = [[1 if (R2 in lines[C2] and not (R2 == p and C2 == m)) else 0 for C2 in [j for j in range(n) if j != l]]
             for R2 in [i for i in range(n) if i != P]]
        out.append(('flag-' + kind, M))
    return out, len(G), len(stab)

if __name__ == '__main__':
    import sys
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    ps, gsize, ssize = pieces(q)
    print(f"q={q} |collineations|={gsize} |flag stabiliser|={ssize}")
    for name, M in ps:
        print(name, 'ones', sum(map(sum, M)))
