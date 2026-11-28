"""Erdős #757: exact search for a (4,5)-set with n points, at most m three-term progressions and
transversal number >= t (i.e. largest Sidon subset <= n - t).

Usage: python3 cell.py n m t [time_limit_seconds]

Method (same idea as ../gadgets/ord.py, without the gadget/port restrictions):
  SAT over ordered progression structures. Vertex labels 0..n-1 are the real order; variable e[a,b,c]
  (a < b < c) says "x_a + x_c = 2 x_b". Clauses: each b is the middle of at most one progression, two
  progressions share at most one point, midpoint monotonicity, at most m progressions, and every
  (n-t+1)-subset contains a progression. Each model is then tested exactly:
    * order: is there a strictly increasing solution of the linear system (LP)?
    * no forced extra relation x_a + x_d = x_b + x_c on the solution space (rank test mod a 61-bit prime).
  A failed test gives a minimal conflicting sub-configuration, which is added as a clause for every
  order-preserving relabelling (CEGAR). UNSAT = no such (4,5)-set (computer search, not proof-logged;
  the LP is floating point). SAT = an explicit integer set, re-verified by brute force.
"""
import itertools, sys, time, random
from fractions import Fraction
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from ortools.linear_solver import pywraplp

P = (1 << 61) - 1


def rref(rows, ncol):
    M = [r[:] for r in rows]; piv = []; rk = 0
    for col in range(ncol):
        pr = next((i for i in range(rk, len(M)) if M[i][col]), None)
        if pr is None: continue
        M[rk], M[pr] = M[pr], M[rk]
        inv = pow(M[rk][col], P - 2, P)
        M[rk] = [v * inv % P for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col]:
                f = M[i][col]
                M[i] = [(vi - f * vr) % P for vi, vr in zip(M[i], M[rk])]
        piv.append(col); rk += 1
    return M[:rk], piv


def rowvec(n, plus, minus):
    r = [0] * n
    for v in plus: r[v] = (r[v] + 1) % P
    for v in minus: r[v] = (r[v] - 1) % P
    return r


def in_rowspace(n, edges, vec):
    rows = [rowvec(n, (a, c), (b, b)) for (a, b, c) in edges]
    R, piv = rref(rows, n)
    v = vec[:]
    for r, col in zip(R, piv):
        if v[col]:
            f = v[col]; v = [(x - f * y) % P for x, y in zip(v, r)]
    return not any(v)


def generic_point(n, edges, rng):
    rows = [rowvec(n, (a, c), (b, b)) for (a, b, c) in edges]
    R, piv = rref(rows, n)
    free = [c for c in range(n) if c not in piv]
    x = [0] * n
    for c in free: x[c] = rng.randrange(P)
    for r, col in zip(R, piv): x[col] = (-sum(r[c] * x[c] for c in free)) % P
    return x


def forced_relation(n, edges, rng):
    """Return a forced relation not explained by the edges, as (plus, minus) with x_p1+x_p2 = x_m1+x_m2,
    or None. Collapses x_a = x_b are returned as ((a,), (b,))."""
    x = generic_point(n, edges, rng)
    seen = {}
    for a in range(n):
        if x[a] in seen: return ((seen[x[a]],), (a,))
        seen[x[a]] = a
    E = {(a, b, c) for (a, b, c) in edges}
    sums = {}
    for a in range(n):
        for d in range(a, n):
            s = (x[a] + x[d]) % P
            if s in sums:
                (b, c) = sums[s]
                # (b,c) + == (a,d) +
                if b == c and (a, b, d) in E: continue
                if a == d and (b, a, c) in E: continue
                return ((a, d), (b, c))
            sums[s] = (a, d)
    return None


def lp_increasing(n, edges):
    s = pywraplp.Solver.CreateSolver("GLOP")
    x = [s.NumVar(0, s.infinity(), f"x{i}") for i in range(n)]
    for i in range(n - 1): s.Add(x[i + 1] - x[i] >= 1)
    for (a, b, c) in edges: s.Add(x[a] + x[c] - 2 * x[b] == 0)
    s.Minimize(x[n - 1])
    return s.Solve() == pywraplp.Solver.OPTIMAL


def minimize(edges, bad):
    core = list(edges)
    for e in list(core):
        trial = [f for f in core if f != e]
        if bad(trial): core = trial
    return core


def lifts(n, core, extra=None):
    """All order-preserving relabellings of a core (and of an optional extra edge)."""
    V = sorted({v for e in core for v in e} | ({v for v in extra} if extra else set()))
    k = len(V); pos = {v: i for i, v in enumerate(V)}
    for W in itertools.combinations(range(n), k):
        yield [tuple(W[pos[v]] for v in e) for e in core], (tuple(W[pos[v]] for v in extra) if extra else None)


def exact_set(n, edges):
    """Rational realization: fix the free coordinates from a float LP optimum, solve the rest exactly."""
    s = pywraplp.Solver.CreateSolver("GLOP")
    x = [s.NumVar(0, s.infinity(), f"x{i}") for i in range(n)]
    g = s.NumVar(0, 1000, "g")
    for i in range(n - 1): s.Add(x[i + 1] - x[i] >= g)
    for (a, b, c) in edges: s.Add(x[a] + x[c] - 2 * x[b] == 0)
    s.Add(x[n - 1] <= 100000)
    s.Maximize(g); s.Solve()
    fl = [x[i].solution_value() for i in range(n)]
    rows = [[Fraction(0)] * n for _ in edges]
    for r, (a, b, c) in zip(rows, edges): r[a] += 1; r[c] += 1; r[b] -= 2
    piv = []; rk = 0
    for col in range(n):
        pr = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if pr is None: continue
        rows[rk], rows[pr] = rows[pr], rows[rk]
        f = rows[rk][col]; rows[rk] = [v / f for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col]; rows[i] = [vi - f * vr for vi, vr in zip(rows[i], rows[rk])]
        piv.append(col); rk += 1
    free = [c for c in range(n) if c not in piv]
    rng = random.Random(1)
    for attempt in range(200):
        y = [Fraction(0)] * n
        for c in free: y[c] = Fraction(round(fl[c] * 4) + (rng.randrange(-3, 4) if attempt else 0), 4)
        for r, col in zip(rows[:rk], piv): y[col] = -sum(r[c] * y[c] for c in free)
        den = 1
        for v in y: den = den * v.denominator // __import__("math").gcd(den, v.denominator)
        A = [int(v * den) for v in y]; A = [v - A[0] for v in A]
        if all(A[i] < A[i + 1] for i in range(n - 1)) and is45(A): return A
    return None


def is45(A):
    for B in itertools.combinations(A, 4):
        if len({abs(p - q) for p, q in itertools.combinations(B, 2)}) < 5: return False
    return True


def sidon_number(A):
    n = len(A)
    aps = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n) if A[i] + A[k] == 2 * A[j]]
    best = 0
    for size in range(n, 0, -1):
        s = Cadical153()
        for e in aps: s.add_clause([-(v + 1) for v in e])
        s.append_formula(CardEnc.atleast(list(range(1, n + 1)), bound=size, top_id=n, encoding=EncType.seqcounter).clauses)
        if s.solve(): return size, len(aps)
    return 0, len(aps)


def search(n, m, t, tlim=1e9, verbose=True, enumerate_all=False, found=None):
    t0 = time.time(); rng = random.Random(0)
    pool = IDPool(); E = {}
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n): E[(a, b, c)] = pool.id(("e", a, b, c))
    s = Cadical153()
    # unique middle
    for b in range(n):
        L = [E[(a, b, c)] for a in range(b) for c in range(b + 1, n)]
        for p, q in itertools.combinations(L, 2): s.add_clause([-p, -q])
    # linear
    for u in range(n):
        for v in range(u + 1, n):
            L = [E[tuple(sorted((u, v, w)))] for w in range(n) if w not in (u, v)]
            for p, q in itertools.combinations(L, 2): s.add_clause([-p, -q])
    # midpoint monotonicity: a<=a', c<=c', not both equal  =>  b < b'
    keys = list(E)
    for (a, b, c) in keys:
        for (a2, b2, c2) in keys:
            if (a, c) != (a2, c2) and a <= a2 and c <= c2 and not b < b2:
                if (a, b, c) < (a2, b2, c2) or True: s.add_clause([-E[(a, b, c)], -E[(a2, b2, c2)]])
    # at most m edges
    if m < n - 2:
        s.append_formula(CardEnc.atmost(list(E.values()), bound=m, vpool=pool, encoding=EncType.seqcounter).clauses)
    # reflection symmetry is not broken (kept simple)
    # every (n-t+1)-subset contains an edge
    for S in itertools.combinations(range(n), n - t + 1):
        s.add_clause([E[e] for e in itertools.combinations(S, 3)])
    nconf = 0
    while True:
        if time.time() - t0 > tlim: return "TIMEOUT", nconf
        if not s.solve(): return "UNSAT", nconf
        model = set(v for v in s.get_model() if v > 0)
        edges = [e for e, v in E.items() if v in model]
        if not lp_increasing(n, edges):
            core = minimize(edges, lambda T: not lp_increasing(n, T))
            for c2, _ in lifts(n, core): s.add_clause([-E[e] for e in c2])
            nconf += 1; continue
        rel = forced_relation(n, edges, rng)
        if rel is None:
            A = exact_set(n, edges)
            if not enumerate_all: return "SAT", (edges, A)
            found.append((edges, A)); s.add_clause([-E[e] for e in edges]); continue
        plus, minus = rel
        vec = rowvec(n, plus, minus)
        core = minimize(edges, lambda T: in_rowspace(n, T, vec))
        extra = None
        if len(plus) == 2:
            # forced 3-AP that is simply missing from the model: allow it as an escape literal
            if minus[0] == minus[1] and plus[0] < minus[0] < plus[1]: extra = (plus[0], minus[0], plus[1])
            if plus[0] == plus[1] and minus[0] < plus[0] < minus[1]: extra = (minus[0], plus[0], minus[1])
        for c2, x2 in lifts(n, core, extra):
            s.add_clause([-E[e] for e in c2] + ([E[x2]] if x2 else []))
        nconf += 1
        if verbose and nconf % 200 == 0: print(f"  conflicts={nconf} t={time.time()-t0:.0f}s", flush=True)


if __name__ == "__main__":
    n, m, t = map(int, sys.argv[1:4]); tlim = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9
    t0 = time.time()
    res, info = search(n, m, t, tlim)
    print(f"n={n} m<={m} tau>={t}: {res} ({time.time()-t0:.1f}s)", flush=True)
    if res == "SAT":
        edges, A = info
        print("edges", edges); print("set", A)
        if A:
            h, k = sidon_number(A)
            print(f"verified (4,5)-set: {is45(A)}; |A|={len(A)}; progressions={k}; largest Sidon subset={h}; slack 3n+2m-11tau={3*n+2*k-11*(n-h)}")
    else:
        print("conflicts:", info)
