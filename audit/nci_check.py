"""Independent Auditor check for claims NCI-1 / NCI-2 (explicit counterexample to the NCI conjecture,
Wilhelm arXiv:2608.27416 lattice P_{p,m}). Stdlib only, exact integers. Written from the paper, not from
explorer/nci/.

  1. Marking m(y=ax+b) = {(x, ax+b): (x-a) mod p < w}, m(x=c) = {(c,y): y < w}: |m(l)| = w, degree d.
  2. Step 3 identities and the quadratic inequality, checked on random sets T (p = 79).
  3. NCI-1: every s in [k, 2k-2] (p=79, d=14, k=161) is excluded by some integer t >= 2.
  4. NCI-2: forbidden sizes for p=67, d=13 (single size suffices for left-linear trees).
  5. Brute force of P_{p,m} (small p, all pairs of marked points used): lattice, levels, Moebius values,
     gadget at b_l has L = line, M = m(l), par(c) <= M, every element a meet of level-1 elements.
  6. Element count p^3 + 2p^2 + 2; "within this method" scan for smaller primes (side claim).
usage: python3 -I audit/nci_check.py [--big]   (--big also brute-forces p = 11, w = 5)
"""
import sys, random, itertools
from collections import Counter


def lines(p):
    out = []
    for a in range(p):
        for b in range(p):
            out.append((('n', a, b), [(x, (a * x + b) % p) for x in range(p)]))
    for c in range(p):
        out.append((('v', c), [(c, y) for y in range(p)]))
    return out


def marking(p, w):
    m = {}
    for name, pts in lines(p):
        if name[0] == 'n':
            m[name] = frozenset(q for q in pts if (q[0] - name[1]) % p < w)
        else:
            m[name] = frozenset(q for q in pts if q[1] < w)
    return m


def check_marking(p, w):
    L = lines(p)
    assert len(L) == p * p + p
    m = marking(p, w)
    assert all(len(m[n]) == w for n, _ in L)
    # each pair of points on exactly one line; each point on p+1 lines
    inc = Counter(q for _, pts in L for q in pts)
    assert len(inc) == p * p and set(inc.values()) == {p + 1}
    deg = Counter(q for s in m.values() for q in s)
    d = max(deg.values())
    hist = Counter(deg[(x, y)] for x in range(p) for y in range(p))
    return m, d, dict(hist)


def excluded(p, d, s):
    """Return the least integer t >= 2 with 2t(p+1)(s-p) - s(s-1) > d s t(t-1), or None."""
    for t in range(2, p + 2):
        if 2 * t * (p + 1) * (s - p) - s * (s - 1) > d * s * t * (t - 1):
            return t
    return None


def quad_ineq_ok(tmax=60, jmax=200):
    for t in range(2, tmax):
        for j in range(0, jmax):
            lhs = (j - 1) * (2 * t - j)
            rhs = t * (t - 1) if j >= 2 else 0
            if lhs > rhs:
                return False
    return True


def step3_random(p, trials, rng):
    L = lines(p)
    for _ in range(trials):
        s = rng.randint(2, p * p)
        T = set(rng.sample([(x, y) for x in range(p) for y in range(p)], s))
        js = [sum(q in T for q in pts) for _, pts in L]
        assert sum(js) == s * (p + 1)
        assert sum(j * (j - 1) for j in js) == s * (s - 1)
        N = sum(j >= 2 for j in js)
        for t in range(2, 12):
            assert t * (t - 1) * N >= 2 * t * (p + 1) * (s - p) - s * (s - 1)


def brute_lattice(p, w):
    """Build P_{p,m} from the paper's description (Sec. 2), with C(w,2) = p-1 so all marked pairs are used."""
    assert w * (w - 1) // 2 == p - 1
    m = marking(p, w)
    L = lines(p)
    names = ['top'] + [('a', x, y) for x in range(p) for y in range(p)]
    lineidx = {}
    for i, (nm, pts) in enumerate(L):
        for z, pr in enumerate(itertools.combinations(sorted(m[nm]), 2)):
            names.append(('c', i, z, pr))
        names.append(('b', i))
        lineidx[i] = (nm, pts)
    names.append('bot')
    idx = {v: k for k, v in enumerate(names)}
    n = len(names)
    assert n == p ** 3 + 2 * p * p + 2, n
    # strict up-sets (ancestors), as described: a < top; c < its two marked points; b < points of its line
    # and its c's; bot < everything.
    up = [0] * n
    A = lambda q: idx[('a', q[0], q[1])]
    for v in names:
        k = idx[v]
        if v == 'top':
            continue
        if v == 'bot':
            up[k] = ((1 << n) - 1) & ~(1 << k)
        elif v[0] == 'a':
            up[k] = 1
        elif v[0] == 'c':
            up[k] = 1 | (1 << A(v[3][0])) | (1 << A(v[3][1]))
        elif v[0] == 'b':
            nm, pts = lineidx[v[1]]
            mask = 1
            for q in pts:
                mask |= 1 << A(q)
            up[k] = mask
    for v in names:
        if v != 'bot' and v != 'top' and v[0] == 'c':
            up[idx[('b', v[1])]] |= 1 << idx[v]
    # transitivity / antisymmetry
    for k in range(n):
        u = up[k]
        assert not (u >> k) & 1
        x = u
        while x:
            lb = x & -x; j = lb.bit_length() - 1; x ^= lb
            assert up[j] & ~u == 0, (names[k], names[j])
    down = [1 << k for k in range(n)]
    for k in range(n):
        x = up[k]
        while x:
            lb = x & -x; j = lb.bit_length() - 1; x ^= lb
            down[j] |= 1 << k
    bydown = {down[k]: k for k in range(n)}
    assert len(bydown) == n
    # meets: the common lower set of any two elements is a principal down-set (finite meet-semilattice
    # with top => lattice)
    for x in range(n):
        dx = down[x]
        for y in range(x + 1, n):
            assert (dx & down[y]) in bydown, (names[x], names[y])
    # levels, Moebius
    order = sorted(range(n), key=lambda k: bin(up[k]).count('1'))
    level, mu = {}, {}
    for k in order:
        ups = [j for j in range(n) if (up[k] >> j) & 1]
        level[k] = 0 if not ups else 1 + max(level[j] for j in ups)
        mu[k] = 1 if not ups else -sum(mu[j] for j in ups)
    kinds = Counter((names[k] if isinstance(names[k], str) else names[k][0], level[k], mu[k]) for k in range(n))
    for v in names:
        k = idx[v]
        if v == 'top':
            assert level[k] == 0 and mu[k] == 1
        elif v == 'bot':
            pass
        elif v[0] == 'a':
            assert level[k] == 1 and mu[k] == -1
        elif v[0] == 'c':
            assert level[k] == 2 and mu[k] == 1
        elif v[0] == 'b':
            assert level[k] == 3 and mu[k] == 0
    # gadget at each b: L = line, M = L \ par(b) = m(l), par(c) <= M
    atoms = [k for k in range(n) if level[k] == 1]
    atommask = sum(1 << k for k in atoms)
    for i, (nm, pts) in lineidx.items():
        kb = idx[('b', i)]
        Q = up[kb]
        Lset = Q & atommask
        assert Lset == sum(1 << A(q) for q in pts)
        # parents (covers) of b: u > b with no z, b < z < u
        par = 0
        x = Q
        while x:
            lb = x & -x; j = lb.bit_length() - 1; x ^= lb
            if not any((Q >> z) & 1 and (up[z] >> j) & 1 for z in range(n) if z != j):
                par |= 1 << j
        M = Lset & ~par
        assert M == sum(1 << A(q) for q in m[nm])
        Cs = [k for k in range(n) if (Q >> k) & 1 and level[k] == 2]
        assert len(Cs) == p - 1
        for c in Cs:
            assert up[c] & atommask & ~M == 0
    # every element != top is the meet of the level-1 elements above it
    full = (1 << n) - 1
    for k in range(n):
        if names[k] == 'top':
            continue
        inter = full
        x = up[k] & atommask | (1 << k if level[k] == 1 else 0)
        while x:
            lb = x & -x; j = lb.bit_length() - 1; x ^= lb
            inter &= down[j]
        assert inter == down[k], names[k]
    # explicit witnesses of Remark 3.4: b = meet of two unmarked points; bot = meet of 3 non-collinear points
    for i, (nm, pts) in lineidx.items():
        un = [q for q in pts if q not in m[nm]]
        assert len(un) >= 2
        assert bydown[down[A(un[0])] & down[A(un[1])]] == idx[('b', i)]
    assert bydown[down[A((0, 0))] & down[A((1, 0))] & down[A((0, 1))]] == idx['bot']
    return n, mu[idx['bot']], kinds


def primes(a, b):
    return [q for q in range(max(a, 2), b) if all(q % r for r in range(2, int(q ** 0.5) + 1))]


def wmin(p):
    w = 2
    while w * (w - 1) // 2 < p - 1:
        w += 1
    return w


def first_window(p, d, kmax):
    for k in range(2, kmax + 1):
        if all(excluded(p, d, s) for s in range(k, 2 * k - 1)):
            return k
    return None


if __name__ == '__main__':
    big = '--big' in sys.argv
    rng = random.Random(20261128)

    print("== quadratic inequality (j-1)(2t-j) <= t(t-1)[j>=2], t<60, j<200:", quad_ineq_ok())
    step3_random(79, 40, rng)
    print("== Step 3 identities and N-bound on 40 random T in AG(2,79): OK")

    for p, w in [(79, 13), (67, 12)]:
        m, d, hist = check_marking(p, w)
        print(f"== p={p} w={w}: |m(l)|={w} on all {p*p+p} lines; C(w,2)={w*(w-1)//2} (p-1={p-1}); "
              f"degree histogram {hist}; d={d}; elements p^3+2p^2+2={p**3+2*p*p+2}")

    p, d, k = 79, 14, 161
    ts = {s: excluded(p, d, s) for s in range(k, 2 * k - 1)}
    bad = [s for s, t in ts.items() if t is None]
    print(f"== NCI-1: window [{k},{2*k-2}] all excluded: {not bad}; t used: {sorted(Counter(ts.values()).items())}")
    assert not bad
    # also with the paper's w=14 (d=15)? only to show sensitivity
    print(f"   (with d=15 the same window works: {all(excluded(79, 15, s) for s in range(k, 2*k-1))})")

    p, d = 67, 13
    ss = [s for s in range(1, p * p + 1) if excluded(p, d, s)]
    print(f"== NCI-2: p=67 d=13 forbidden sizes: {ss[0]}..{ss[-1]} ({len(ss)} sizes, contiguous: "
          f"{ss == list(range(ss[0], ss[-1] + 1))})" if ss else "== NCI-2: none")
    assert 158 in ss and ss == list(range(158, 232))
    print(f"   p=61 d=w+1={wmin(61)+1}: forbidden sizes {[s for s in range(1, 61*61+1) if excluded(61, wmin(61)+1, s)][:3]}")

    # side claim (README 'How small'): with d = w+1 and these quadratics, least prime with a window k <= 12p
    res = {q: first_window(q, wmin(q) + 1, 12 * q) for q in primes(5, 90)}
    print("== side claim, least window k (d=w+1, k<=12p):", {q: k for q, k in res.items() if q >= 53})

    for p, w in ([(7, 4), (11, 5)] if big else [(7, 4)]):
        n, mubot, kinds = brute_lattice(p, w)
        print(f"== brute force P_({p},m), w={w}: {n} elements = p^3+2p^2+2; lattice OK; levels/mu OK "
              f"(a:-1, c:+1, b:0); gadget M = m(l) for all lines; every element a meet of atoms; mu(bot)={mubot}")
    print("ALL CHECKS PASSED")
