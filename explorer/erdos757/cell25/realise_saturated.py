"""Exact realisability of a saturated structure (m = n - 2) as the progression hypergraph of a real (4,5)-set, in any order.

In a real (4,5)-set with m = n - 2 progressions, every point except the smallest and largest is the middle of exactly one
progression (a point is the middle of at most one, and the two extreme points of none), so a realisation picks a middle in
each edge, all middles distinct. Backtracking over edges (adjacent edges first): after each choice, take a generic point of
the solution space of the chosen equations x_a + x_c = 2 x_b and prune if a relation that must NOT hold in a (4,5)-set is
already forced: two equal points, a 3-term AP (u,v,w) that is not an edge, or is an edge whose middle is already chosen
differently, or x_a + x_d = x_b + x_c on four distinct points. (Adding equations only enlarges the set of forced relations,
so pruning is sound.) Coincidences are detected at a random point mod p = 2^61 - 1 and then CONFIRMED by an exact rational
row-space test, so a pruned branch is pruned for a proven reason. A full assignment that survives is realisable (generic
point, sorted): it is printed with an exact integer set and re-checked by brute force.
Usage: python3 realise_saturated.py CELLFILE   (lines "C n m a.b.c ...")"""
import sys, os, itertools, random
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "census"))
from realise import in_rowspace, rowvec, nullspace
from fractions import Fraction

P = (1 << 61) - 1

def generic_modp(n, eqs, rng):
    rows = []
    for (a, b, c) in eqs:
        r = [0] * n; r[a] += 1; r[c] += 1; r[b] = (r[b] - 2) % P; rows.append(r)
    piv = []; rk = 0
    for col in range(n):
        pr = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if pr is None: continue
        rows[rk], rows[pr] = rows[pr], rows[rk]
        inv = pow(rows[rk][col], P - 2, P); rows[rk] = [v * inv % P for v in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                f = rows[i][col]; rows[i] = [(x - f * y) % P for x, y in zip(rows[i], rows[rk])]
        piv.append(col); rk += 1
    free = [c for c in range(n) if c not in piv]
    x = [0] * n
    for c in free: x[c] = rng.randrange(P)
    for r, col in zip(rows[:rk], piv): x[col] = (-sum(r[c] * x[c] for c in free)) % P
    return x

def bad_relation(n, eqs, edgeset, midof, rng):
    """Return a proven forbidden relation forced by eqs, or None."""
    x = generic_modp(n, eqs, rng)
    inv2 = pow(2, P - 2, P)
    pos = {}
    for v in range(n):
        if x[v] in pos and in_rowspace(n, eqs, rowvec(n, (v,), (pos[x[v]],))): return ("collapse", v, pos[x[v]])
        pos.setdefault(x[v], v)
    for u, w in itertools.combinations(range(n), 2):
        mval = (x[u] + x[w]) * inv2 % P
        v = pos.get(mval)
        if v is None or v in (u, w): continue
        e = tuple(sorted((u, v, w)))
        if e in edgeset and midof.get(e, v) == v: continue
        if in_rowspace(n, eqs, rowvec(n, (u, w), (v, v))): return ("ap", u, v, w)
    sums = {}
    for a, d in itertools.combinations(range(n), 2):
        s = (x[a] + x[d]) % P
        for (b, c) in sums.get(s, []):
            if len({a, b, c, d}) == 4 and in_rowspace(n, eqs, rowvec(n, (a, d), (b, c))): return ("sum", a, d, b, c)
        sums.setdefault(s, []).append((a, d))
    return None

def search(n, edges):
    rng = random.Random(1)
    edgeset = set(edges)
    # order: BFS over edges by shared vertices
    order = [edges[0]]; rest = edges[1:]
    while rest:
        seen = {v for e in order for v in e}
        rest.sort(key=lambda e: -len(seen & set(e)))
        order.append(rest.pop(0))
    stats = {"nodes": 0, "prunes": {}}
    sols = []
    def rec(i, eqs, used, midof):
        stats["nodes"] += 1
        if i > 0:
            br = bad_relation(n, eqs, edgeset, midof, rng)
            if br: stats["prunes"][br[0]] = stats["prunes"].get(br[0], 0) + 1; return
        if i == len(order):
            sols.append(list(eqs)); return
        e = order[i]
        for b in e:
            if b in used: continue
            a, c = [v for v in e if v != b]
            midof[e] = b
            rec(i + 1, eqs + [(a, b, c)], used | {b}, midof)
            del midof[e]
            if sols: return
    rec(0, [], frozenset(), {})
    return sols, stats

def exact_set(n, eqs):
    B = nullspace(n, eqs); rng = random.Random(5)
    c = [rng.randrange(1, 10**9) for _ in B]
    x = [sum(ci * b[i] for ci, b in zip(c, B)) for i in range(n)]
    den = 1
    for v in x: den = den * v.denominator // __import__("math").gcd(den, v.denominator)
    X = sorted(int(v * den) for v in x); return [v - X[0] for v in X]

if __name__ == "__main__":
    for line in open(sys.argv[1]):
        if not line.startswith("C "): continue
        parts = line.split(); n = int(parts[1])
        edges = [tuple(int(v) for v in p.split(".")) for p in parts[3:]]
        sols, st = search(n, edges)
        if sols:
            X = exact_set(n, sols[0])
            ok45 = all(len({abs(p - q) for p, q in itertools.combinations(B, 2)}) >= 5 for B in itertools.combinations(X, 4))
            aps = sum(1 for i, j, k in itertools.combinations(X, 3) if i + k == 2 * j)
            print("REALISABLE", line.strip(), "set", X, "is45", ok45, "APs", aps, flush=True)
        else:
            print("NOT REALISABLE", line.strip(), "nodes", st["nodes"], "prunes", st["prunes"], flush=True)
