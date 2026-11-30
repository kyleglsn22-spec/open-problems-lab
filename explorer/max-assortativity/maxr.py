#!/usr/bin/env python3
"""Exact maximum assortativity for a fixed degree sequence.

Idea: with the degree sequence fixed, Newman's r is an increasing affine function of
S = sum over edges of d_u*d_v.  Group vertices by degree.  A graph is described (for S)
by its joint degree matrix e[k][l] = number of edges between degree-k and degree-l
vertices.  Stanton & Pinar (2012) / Amanatidis-Green-Mihail: an integer symmetric
matrix is realisable by a simple graph iff
    sum_l e[k][l] (+ e[k][k] counted twice) = k*n_k,  e[k][l] <= n_k*n_l,  e[k][k] <= C(n_k,2).
So max S is a small integer program over degree classes.  We solve it with HiGHS,
also solve the LP relaxation (a valid upper bound), and BUILD an explicit graph from the
integer solution and recompute r from the edge list, so the lower bound is certified
independently of the theorem.
"""
import sys, json, math, random, time
import numpy as np
from scipy.optimize import milp, linprog, LinearConstraint, Bounds
from scipy.sparse import lil_matrix
import networkx as nx

VERSION = "maxr-1.0"

def assortativity_from_edges(deg, edges):
    m = len(edges)
    s1 = s2 = s3 = 0.0
    for u, v in edges:
        a, b = deg[u], deg[v]
        s1 += a * b; s2 += (a + b) / 2.0; s3 += (a * a + b * b) / 2.0
    num = s1 / m - (s2 / m) ** 2
    den = s3 / m - (s2 / m) ** 2
    return num / den

def r_from_S(degseq, S):
    m = sum(degseq) / 2
    s2 = sum(d * d for d in degseq) / 2.0
    s3 = sum(d ** 3 for d in degseq) / 2.0
    mu = s2 / m
    return (S / m - mu * mu) / (s3 / m - mu * mu)

def classes(degseq):
    cnt = {}
    for d in degseq:
        if d > 0: cnt[d] = cnt.get(d, 0) + 1
    ks = sorted(cnt)
    return ks, [cnt[k] for k in ks]

def solve_jdm(degseq, integral=True, time_limit=600):
    ks, ns = classes(degseq)
    K = len(ks)
    pairs = [(i, j) for i in range(K) for j in range(i, K)]
    P = len(pairs)
    c = np.array([-ks[i] * ks[j] for i, j in pairs], dtype=float)
    ub = np.array([ns[i] * (ns[i] - 1) // 2 if i == j else ns[i] * ns[j] for i, j in pairs], dtype=float)
    A = lil_matrix((K, P))
    for p, (i, j) in enumerate(pairs):
        if i == j: A[i, p] += 2
        else: A[i, p] += 1; A[j, p] += 1
    b = np.array([ks[i] * ns[i] for i in range(K)], dtype=float)
    A = A.tocsr()
    if integral:
        res = milp(c, constraints=LinearConstraint(A, b, b), bounds=Bounds(0, ub),
                   integrality=np.ones(P), options={"time_limit": time_limit, "mip_rel_gap": 0})
    else:
        res = linprog(c, A_eq=A, b_eq=b, bounds=list(zip([0]*P, ub)), method="highs")
    if res.x is None:
        return None
    e = {pairs[p]: res.x[p] for p in range(P)}
    return ks, ns, e, -res.fun, res

def build_graph(degseq, ks, ns, e):
    """Explicit simple graph with the given (integer) joint degree matrix."""
    K = len(ks)
    e = {p: int(round(v)) for p, v in e.items()}
    # vertices per class
    verts, vid = [], 0
    for i in range(K):
        verts.append(list(range(vid, vid + ns[i]))); vid += ns[i]
    # deal stubs round-robin: per-block degrees differ by <= 1
    blockdeg = {}  # (i,j) -> {vertex: deg in block, from side i}
    for i in range(K):
        t = 0
        for j in range(K):
            p = (min(i, j), max(i, j))
            need = 2 * e[p] if i == j else e[p]
            dd = {}
            for _ in range(need):
                v = verts[i][t % ns[i]]; dd[v] = dd.get(v, 0) + 1; t += 1
            blockdeg[(i, j)] = dd
        if t != ks[i] * ns[i]: raise ValueError("stub count mismatch")
    edges = []
    for i in range(K):
        for j in range(i, K):
            if i == j:
                dd = blockdeg[(i, i)]
                if not dd: continue
                vs = list(dd); seq = [dd[v] for v in vs]
                if sum(seq) == 0: continue
                G = nx.havel_hakimi_graph(seq)
                edges += [(vs[a], vs[b]) for a, b in G.edges()]
            else:
                A = blockdeg[(i, j)]; B = blockdeg[(j, i)]
                if not A: continue
                av = list(A); bv = list(B)
                G = nx.bipartite.havel_hakimi_graph([A[v] for v in av], [B[v] for v in bv])
                na = len(av)
                for x, y in G.edges():
                    if x > y: x, y = y, x
                    edges.append((av[x], bv[y - na]))
    deg = {}
    for i in range(K):
        for v in verts[i]: deg[v] = ks[i]
    # verify
    got = {}
    es = set()
    for u, v in edges:
        if u == v: raise ValueError("loop in rebuilt graph")
        key = (min(u, v), max(u, v))
        if key in es: raise ValueError("repeated edge in rebuilt graph")
        es.add(key)
        got[u] = got.get(u, 0) + 1; got[v] = got.get(v, 0) + 1
    if any(got.get(v, 0) != deg[v] for v in deg): raise ValueError("degree mismatch in rebuilt graph")
    return deg, edges

def max_assortativity(degseq, time_limit=600):
    out = {"n": len(degseq), "m": sum(degseq) // 2}
    t = time.time()
    ks, ns, e, S, res = solve_jdm(degseq, True, time_limit)
    lp = solve_jdm(degseq, False)
    deg, edges = build_graph(degseq, ks, ns, e)
    r_built = assortativity_from_edges(deg, edges)
    out.update(classes=len(ks), S_ilp=S, S_lp=lp[3], r_max=r_built,
               r_lp_upper=r_from_S(degseq, lp[3]), r_ilp=r_from_S(degseq, S),
               mip_status=res.message, seconds=round(time.time() - t, 2))
    return out, deg, edges

def capacity_bound(degseq):
    """Simple closed-form upper bound: a vertex of degree d has d distinct neighbours,
    so its neighbour-degree sum is at most the sum of the d largest other degrees."""
    ds = sorted(degseq, reverse=True)
    pref = np.concatenate([[0], np.cumsum(ds)])
    tot = 0.0
    for idx, d in enumerate(ds):
        # top d degrees excluding this vertex itself
        if idx < d: s = pref[d + 1] - ds[idx]
        else: s = pref[d]
        tot += d * s
    return r_from_S(degseq, tot / 2)

def selftest():
    # brute force: all graphs on small sequences via exhaustive edge subsets
    import itertools
    rng = random.Random(1)
    checked = 0
    for trial in range(60):
        n = rng.randint(4, 7)
        G = nx.gnp_random_graph(n, rng.uniform(0.3, 0.8), seed=rng.randint(0, 10**6))
        degseq = [d for _, d in G.degree()]
        if len(set(degseq)) < 2 or 0 in degseq: continue
        m = sum(degseq) // 2
        best = -9
        allp = list(itertools.combinations(range(n), 2))
        for E in itertools.combinations(allp, m):
            dd = [0] * n
            for u, v in E: dd[u] += 1; dd[v] += 1
            if dd == degseq:
                best = max(best, assortativity_from_edges(degseq, E))
        out, _, _ = max_assortativity(degseq)
        assert abs(out["r_max"] - best) < 1e-9, (degseq, out, best)
        assert capacity_bound(degseq) >= best - 1e-9
        checked += 1
    print(f"SELFTEST PASS {VERSION}: {checked} random sequences match brute force")

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        selftest()

def nearest_bound(degseq):
    """Upper bound on r via 1 - r = sum_edges (d_u-d_v)^2 / (2 m Var_e).
    Each vertex v needs d_v distinct neighbours; the cheapest possible are the d_v other
    vertices whose degrees are nearest to d_v.  Summing over v counts each edge twice."""
    ds = sorted(degseq)
    n = len(ds); m = sum(ds) / 2
    tot = 0.0
    for i, d in enumerate(ds):
        # two-pointer: take d nearest (by |d - d_j|) among j != i
        lo, hi, cost = i - 1, i + 1, 0.0
        for _ in range(d):
            if lo >= 0 and (hi >= n or d - ds[lo] <= ds[hi] - d):
                cost += (d - ds[lo]) ** 2; lo -= 1
            else:
                cost += (ds[hi] - d) ** 2; hi += 1
        tot += cost
    D = tot / 2  # lower bound on sum over edges of (a-b)^2
    s2 = sum(x * x for x in ds) / 2.0; s3 = sum(x ** 3 for x in ds) / 2.0
    mu = s2 / m
    var = s3 / m - mu * mu
    return 1 - D / (2 * m * var)

def _charge(ds):
    n = len(ds); D = 0.0
    for h, d in enumerate(ds):
        need = min(d - h, n - 1 - h)
        if need > 0:
            D += sum((d - ds[h + 1 + j]) ** 2 for j in range(need))
    return D

def rank_bound(degseq, both=True):
    """Sharper upper bound ("too few peers").  Sort vertices by degree, descending, and charge
    each edge (cost (d_u-d_v)^2) to its higher-ranked endpoint.  A vertex at rank h (h vertices
    above it) has at most h higher-ranked neighbours, so at least (d - h)^+ of its edges go to
    lower-ranked, distinct vertices; the cheapest choice is the next (d-h)^+ vertices below it.
    Every edge is charged once, so the sum is a valid lower bound on sum_edges (d_u-d_v)^2.
    The same argument read from the bottom (charge each edge to its LOWER endpoint; a vertex
    with g vertices below it has at most g lower neighbours) is also valid; with both=True we
    take the better of the two.  For power laws only the top version ever binds."""
    ds = sorted(degseq, reverse=True)
    m = sum(ds) / 2
    D = _charge(ds)
    if both:
        D = max(D, _charge(sorted(degseq)))
    s2 = sum(x * x for x in ds) / 2.0; s3 = sum(x ** 3 for x in ds) / 2.0
    mu = s2 / m
    var = s3 / m - mu * mu
    return 1 - D / (2 * m * var)
