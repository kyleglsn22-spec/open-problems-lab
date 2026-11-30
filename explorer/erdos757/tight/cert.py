"""Q8-style certificate that a configuration H (points 0..n-1, triples) occurs in NO real (4,5)-set as a set of
progressions (as a sub-hypergraph, induced or not), in any order.
In a (4,5)-set every progression has a middle and no point is the middle of two progressions (that would give
x_a + x_c = x_b + x_d). For every choice of middles (3^m cases) we show one of:
  same_middle  two edges get the same middle;
  collision    x_p = x_q is a rational combination of the chosen equations x_a + x_c - 2 x_b = 0;
  sum          x_a + x_d = x_b + x_c on four distinct points is forced (two equal distances among 4 points: at most 4);
  linear_ap    x_u + x_w = 2 x_v is forced for a triple that is not an edge but shares two points with an edge
               (the 4 points of the union then carry two equal distances: at most 4 distinct distances).
Each forced relation comes with integer multipliers, re-checked exactly. Forced relations stay forced when more
progressions are present, so the certificate covers every (4,5)-set whose progressions include H's edges.
Usage: python3 cert.py NAME "a.b.c a.b.c ..." > NAME.json"""
import itertools, json, sys
from fractions import Fraction
from math import lcm

def express(N, rows, target):
    k = len(rows); A = [[Fraction(rows[i][j]) for i in range(k)] + [Fraction(target[j])] for j in range(N)]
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

def nullspace(N, rows):
    """basis of {x : r.x = 0 for all rows}, exact."""
    A = [[Fraction(v) for v in r] for r in rows]; piv = []; r = 0
    for c in range(N):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; f = A[r][c]; A[r] = [v / f for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                g = A[i][c]; A[i] = [a - g * b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    out = []
    for fcol in (c for c in range(N) if c not in piv):
        x = [Fraction(0)] * N; x[fcol] = Fraction(1)
        for i, pc in enumerate(piv): x[pc] = -A[i][fcol]
        out.append(x)
    return out

def vec(N, plus, minus):
    v = [0] * N
    for a in plus: v[a] += 1
    for a in minus: v[a] -= 1
    return v

def candidates(N, edges):
    E = [set(e) for e in edges]; Es = {tuple(sorted(e)) for e in edges}
    for p, q in itertools.combinations(range(N), 2): yield ("collision", (p,), (q,))
    for a, b, c, d in itertools.combinations(range(N), 4):
        for (p, q), (r, s) in (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))): yield ("sum", (p, q), (r, s))
    for u, w in itertools.combinations(range(N), 2):
        for v in range(N):
            t = tuple(sorted((u, v, w)))
            if v in (u, w) or t in Es or not any(len(set(t) & f) >= 2 for f in E): continue
            yield ("linear_ap", (u, w), (v, v))

def certify(edges):
    N = 1 + max(v for e in edges for v in e); res = []; ok = True
    cands = list(candidates(N, edges))
    for choice in itertools.product(range(3), repeat=len(edges)):
        ori = []
        for e, k in zip(edges, choice):
            b = e[k]; a, c = [v for v in e if v != b]; ori.append((a, b, c))
        mids = [b for _, b, _ in ori]
        dup = [m for m in set(mids) if mids.count(m) > 1]
        if dup: res.append({"middles": mids, "kill": "same_middle", "point": dup[0]}); continue
        rows = [vec(N, (a, c), (b, b)) for a, b, c in ori]; found = None
        B = nullspace(N, rows)
        for kind, plus, minus in cands:
            # forced iff the relation vanishes on the whole solution space (B spans it); then get exact multipliers
            if any(sum(b[v] for v in plus) != sum(b[v] for v in minus) for b in B): continue
            lam = express(N, rows, vec(N, plus, minus))
            if lam is not None:
                L = lcm(*[v.denominator for v in lam])
                found = {"middles": mids, "kill": kind, "relation": [list(plus), list(minus)], "scale": L,
                         "multipliers": [int(v * L) for v in lam]}; break
        if found is None: ok = False; found = {"middles": mids, "kill": None}
        res.append(found)
    for r in res:  # exact re-check
        if r["kill"] in ("collision", "sum", "linear_ap"):
            tot = [0] * N
            for lam, e, b in zip(r["multipliers"], edges, r["middles"]):
                a, c = [v for v in e if v != b]; tot[a] += lam; tot[c] += lam; tot[b] -= 2 * lam
            plus, minus = r["relation"]; want = [r["scale"] * x for x in vec(N, plus, minus)]
            assert tot == want, r
    summary = {}
    for r in res: summary[str(r["kill"])] = summary.get(str(r["kill"]), 0) + 1
    return ok, summary, res

if __name__ == "__main__":
    name = sys.argv[1]; edges = [tuple(int(x) for x in t.split(".")) for t in sys.argv[2].split()]
    ok, summary, res = certify(edges)
    # same_middle cases are omitted from the file (verify_certs.py re-enumerates all 3^m choices and checks them directly)
    res = [r for r in res if r["kill"] != "same_middle"]
    print(json.dumps({"name": name, "edges": edges, "all_killed": ok, "summary": summary, "cases": res}, separators=(",", ":")))
    print(name, "all %d middle choices killed:" % 3 ** len(edges), ok, summary, file=sys.stderr)
