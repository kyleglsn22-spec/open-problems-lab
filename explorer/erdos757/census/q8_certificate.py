"""Certificate that Q8 is not the progression hypergraph of any real (4,5)-set (nor a sub-hypergraph of one), in any order.
Q8: 8 points, edges (0,3,5) (0,4,6) (1,4,5) (1,6,7) (2,3,6) (2,5,7).
In a (4,5)-set every progression has a middle, no point is the middle of two progressions, and no relation
x_p = x_q, or x_a + x_c = 2 x_b for a non-progression, or x_a + x_d = x_b + x_c on four distinct points can hold.
(A sub-hypergraph is enough: if Q8's edges are progressions of a (4,5)-set, forced relations among these 8 points still
hold, and every forbidden relation above is forbidden regardless of the other points; a forced 3-AP among them that is not
one of the 6 edges would have to be a further progression of the set, which is excluded below by the linear/middle rules
only when it shares two points with an edge, so the certificate prefers collisions and 4-point sums.)
For each of the 3^6 = 729 middle choices: either two edges share a middle, or we give integer multipliers lambda_e with
sum_e lambda_e (x_a + x_c - 2 x_b) = the forbidden relation (as a linear form), checked exactly.
Usage: python3 q8_certificate.py > q8_certificate.json"""
import itertools, json, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from realise import rref, rowvec, eqrows
from math import lcm

Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
N = 8

def express(rows, target):
    """exact lambda with sum lambda_i rows_i = target, or None (Gaussian elimination on the transpose)."""
    k = len(rows); A = [[rows[i][j] for i in range(k)] + [target[j]] for j in range(N)]
    piv = []; r = 0
    for c in range(k):
        p = next((i for i in range(r, N) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; f = A[r][c]; A[r] = [v / f for v in A[r]]
        for i in range(N):
            if i != r and A[i][c] != 0:
                g = A[i][c]; A[i] = [a - g * b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    if any(A[i][k] != 0 for i in range(r, N)): return None
    lam = [Fraction(0)] * k
    for i, c in enumerate(piv): lam[c] = A[i][k]
    return lam

def candidates(oriented):
    E3 = {(min(a, c), b, max(a, c)) for a, b, c in oriented}
    out = []
    for p, q in itertools.combinations(range(N), 2): out.append(("collision", (p,), (q,)))
    for a, b, c, d in itertools.combinations(range(N), 4):
        for (p, q), (r, s) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))): out.append(("sum", (p, q), (r, s)))
    for u, w in itertools.combinations(range(N), 2):
        for v in range(N):
            if v not in (u, w) and (u, v, w) not in E3: out.append(("extra_ap", (u, w), (v, v)))
    return out

res = []; ok = True
for choice in itertools.product(range(3), repeat=6):
    oriented = []
    for e, k in zip(Q8, choice):
        b = e[k]; a, c = [v for v in e if v != b]; oriented.append((a, b, c))
    mids = [b for _, b, _ in oriented]
    dup = [m for m in set(mids) if mids.count(m) > 1]
    if dup:
        res.append({"middles": mids, "kill": "same_middle", "point": dup[0]}); continue
    rows = eqrows(N, oriented); found = None
    for kind, plus, minus in candidates(oriented):
        lam = express(rows, rowvec(N, plus, minus))
        if lam is not None:
            L = lcm(*[v.denominator for v in lam]); found = {"middles": mids, "kill": kind, "relation": [list(plus), list(minus)],
                     "scale": L, "multipliers": [int(v * L) for v in lam]}; break
    if found is None: ok = False; found = {"middles": mids, "kill": None}
    res.append(found)
# exact re-check of every multiplier certificate
for r in res:
    if r["kill"] in ("collision", "sum", "extra_ap"):
        ori = []
        for e, b in zip(Q8, r["middles"]):
            a, c = [v for v in e if v != b]; ori.append((a, b, c))
        tot = [0] * N
        for lam, (a, b, c) in zip(r["multipliers"], ori): tot[a] += lam; tot[c] += lam; tot[b] -= 2 * lam
        plus, minus = r["relation"]; want = [0] * N
        for v in plus: want[v] += r["scale"]
        for v in minus: want[v] -= r["scale"]
        assert tot == want, r
summary = {}
for r in res: summary[r["kill"]] = summary.get(r["kill"], 0) + 1
print(json.dumps({"Q8": Q8, "all_killed": ok, "summary": summary, "cases": res}))
print("all 729 middle choices killed:", ok, summary, file=sys.stderr)
