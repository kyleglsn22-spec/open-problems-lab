"""Exact (rational) realisability test for an ordered abstract progression structure.

Structure: n labels (the real order) and triples (a, b, c), a < b < c, meaning x_a + x_c = 2 x_b. Let V be the
solution space of these equations. The structure is REALISABLE (some real (4,5)-set has exactly these
progressions, in this order) iff
  (1) some x in V is strictly increasing, and
  (2) no linear relation of the form  x_p = x_q,  x_a + x_c = 2 x_b (a non-triple), or x_a + x_d = x_b + x_c
      (four distinct labels) vanishes identically on V.
Proof sketch of "if": the strictly increasing points of V form a non-empty open cone in V; each relation in (2) is
a hyperplane not containing V, so a point of the cone avoids all of them; that point has no repeated difference in
any 4 points except the one coming from a triple, and two triples never share two points (linear), so every 4 points
have >= 5 distinct differences, and its progressions are exactly the triples. "Only if" is immediate.

Everything here is exact: (1) is decided by an exact simplex on the Motzkin alternative
  exists y >= 0, sum y = 1, lambda:  sum_i y_i (e_{i+1} - e_i) = sum_e lambda_e (e_a + e_c - 2 e_b),
whose solution (y, lambda) is printed as an ORDER certificate; (2) is decided by exact row-space membership.
For a failure we also return a deletion-minimal core (fewest triples needed for the same obstruction), compressed
to its own labels: these cores are the forbidden patterns.
"""
from fractions import Fraction
import random


def rowvec(n, plus, minus):
    r = [Fraction(0)] * n
    for v in plus: r[v] += 1
    for v in minus: r[v] -= 1
    return r


def rref(rows, ncol):
    M = [r[:] for r in rows]; piv = []; rk = 0
    for col in range(ncol):
        pr = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
        if pr is None: continue
        M[rk], M[pr] = M[pr], M[rk]
        f = M[rk][col]; M[rk] = [v / f for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][col] != 0:
                g = M[i][col]; M[i] = [a - g * b for a, b in zip(M[i], M[rk])]
        piv.append(col); rk += 1
    return M[:rk], piv


def eqrows(n, edges):
    return [rowvec(n, (a, c), (b, b)) for (a, b, c) in edges]


def in_rowspace(n, edges, vec):
    R, piv = rref(eqrows(n, edges), n)
    v = vec[:]
    for r, col in zip(R, piv):
        if v[col] != 0:
            f = v[col]; v = [x - f * y for x, y in zip(v, r)]
    return all(x == 0 for x in v)


def nullspace(n, edges):
    R, piv = rref(eqrows(n, edges), n)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        x = [Fraction(0)] * n; x[f] = Fraction(1)
        for r, col in zip(R, piv): x[col] = -r[f]
        basis.append(x)
    return basis


# ------------------------------------------------------------- exact phase-1 simplex
def feasible_eq(A, b):
    """Exact: find w >= 0 with A w = b (A list of rows of Fractions). Returns w or None. Bland's rule."""
    m = len(A); k = len(A[0])
    A = [r[:] for r in A]; b = b[:]
    for i in range(m):
        if b[i] < 0: A[i] = [-x for x in A[i]]; b[i] = -b[i]
    # tableau with artificials k..k+m-1
    T = [A[i] + [Fraction(1 if j == i else 0) for j in range(m)] + [b[i]] for i in range(m)]
    basis = [k + i for i in range(m)]
    N = k + m
    cost = [Fraction(0)] * k + [Fraction(1)] * m
    while True:
        # reduced costs
        red = cost[:]
        for i in range(m):
            cb = cost[basis[i]]
            if cb != 0:
                for j in range(N): red[j] -= cb * T[i][j]
        enter = next((j for j in range(N) if red[j] < 0 and j not in basis), None)
        if enter is None: break
        ratios = [(T[i][N] / T[i][enter], basis[i], i) for i in range(m) if T[i][enter] > 0]
        if not ratios: break  # unbounded cannot happen in phase 1
        _, _, r = min(ratios)
        p = T[r][enter]; T[r] = [x / p for x in T[r]]
        for i in range(m):
            if i != r and T[i][enter] != 0:
                g = T[i][enter]; T[i] = [x - g * y for x, y in zip(T[i], T[r])]
        basis[r] = enter
    w = [Fraction(0)] * N
    for i in range(m): w[basis[i]] = T[i][N]
    if any(w[j] != 0 for j in range(k, N)): return None
    return w[:k]


def order_certificate(n, edges):
    """None if a strictly increasing solution exists; otherwise (y, lam) exact Motzkin certificate."""
    if n <= 1: return None
    me = len(edges)
    # variables: y_0..y_{n-2} >= 0, lam+_e, lam-_e >= 0
    rows = []
    for v in range(n):
        r = []
        for i in range(n - 1): r.append(Fraction((1 if v == i + 1 else 0) - (1 if v == i else 0)))
        for (a, b, c) in edges:
            co = (1 if v in (a, c) else 0) - (2 if v == b else 0)
            r.append(Fraction(-co))
        for (a, b, c) in edges:
            co = (1 if v in (a, c) else 0) - (2 if v == b else 0)
            r.append(Fraction(co))
        rows.append(r)
    rows.append([Fraction(1)] * (n - 1) + [Fraction(0)] * (2 * me))
    rhs = [Fraction(0)] * n + [Fraction(1)]
    w = feasible_eq(rows, rhs)
    if w is None: return None
    y = w[:n - 1]; lam = [w[n - 1 + i] - w[n - 1 + me + i] for i in range(me)]
    return y, lam


def check_order_cert(n, edges, cert):
    y, lam = cert
    if any(v < 0 for v in y) or sum(y) != 1: return False
    tot = [Fraction(0)] * n
    for i in range(n - 1): tot[i + 1] += y[i]; tot[i] -= y[i]
    for l, (a, b, c) in zip(lam, edges): tot[a] -= l; tot[c] -= l; tot[b] += 2 * l
    return all(v == 0 for v in tot)


# ------------------------------------------------------------- forced relations
def forced_relations(n, edges, rng=None):
    """All relations of type (2) that vanish identically on V. Returned as list of (kind, plus, minus)."""
    rng = rng or random.Random(12345)
    basis = nullspace(n, edges)
    E = set(edges)
    for _ in range(5):
        coef = [rng.randrange(1, 10**12) for _ in basis]
        x = [sum(c * b[i] for c, b in zip(coef, basis)) for i in range(n)]
        cands = []
        for p in range(n):
            for q in range(p + 1, n):
                if x[p] == x[q]: cands.append(("COLLAPSE", (p,), (q,)))
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    if x[a] + x[c] == 2 * x[b] and (a, b, c) not in E: cands.append(("FORCED_AP", (a, c), (b, b)))
        sums = {}
        for a in range(n):
            for d in range(a + 1, n):
                sums.setdefault(x[a] + x[d], []).append((a, d))
        for s, L in sums.items():
            for (a, d), (b, c) in __import__("itertools").combinations(L, 2):
                if len({a, b, c, d}) == 4: cands.append(("FORCED_SUM", (a, d), (b, c)))
        out = [c for c in cands if in_rowspace(n, edges, rowvec(n, c[1], c[2]))]
        if len(out) == len(cands): return out
    return out


def compress(edges, extra=()):
    V = sorted({v for e in edges for v in e} | set(extra)); pos = {v: i for i, v in enumerate(V)}
    return len(V), [tuple(pos[v] for v in e) for e in edges], pos


def minimize(edges, bad):
    core = list(edges)
    for e in list(core):
        trial = [f for f in core if f != e]
        if bad(trial): core = trial
    return core


def classify(n, edges):
    edges = [tuple(e) for e in edges]
    cert = order_certificate(n, edges)
    if cert is not None:
        assert check_order_cert(n, edges, cert)
        core = minimize(edges, lambda T: order_certificate(n, T) is not None)
        # an order obstruction only involves labels spanned by the core's triples; compress (order kept)
        k, ce, _ = compress(core)
        cc = order_certificate(k, ce); assert cc is not None and check_order_cert(k, ce, cc)
        return {"verdict": "ORDER", "core": [list(e) for e in ce], "core_n": k,
                "cert_y": [str(v) for v in cc[0]], "cert_lambda": [str(v) for v in cc[1]]}
    rels = forced_relations(n, edges)
    if rels:
        kind, plus, minus = rels[0]
        vec = rowvec(n, plus, minus)
        core = minimize(edges, lambda T: in_rowspace(n, T, vec))
        k, ce, pos = compress(core, set(plus) | set(minus))
        return {"verdict": kind, "relation": [[pos[v] for v in plus], [pos[v] for v in minus]],
                "core": [list(e) for e in ce], "core_n": k, "n_forced": len(rels)}
    return {"verdict": "REALISABLE"}
