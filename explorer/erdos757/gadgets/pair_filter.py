"""Cheap pre-filter and mirror-symmetry reduction for ord_pair.py (Erdős #757, idea card 3).

ord_pair.py solves one SAT instance per port pair (portsA, portsB). For (11, 13) that is 7,920 hard instances
(about 5 minutes each). This script removes most of them soundly before any hard solve.

1. Lower bounds. For one gadget alone with ports (p, q), L[s][t] = the smallest W[s][t] over every ordered
   progression structure that satisfies the gadget rules (each inner point is the middle of exactly one
   progression, two progressions share at most one point, min/max and the two ports not both in progressions).
   W[s][t] is defined exactly as in ord_pair.Gadget.growth. Geometry is ignored, so the true minimum over real
   gadgets is >= L: every bound below is sound. L = None means some structure has no independent set with that
   boundary, so the entry gives no bound.
2. Cycle test. A certificate needs W_A[s][t] <= gA + piB(t) - piA(s) and W_B[t][u] <= gB + piA(u) - piB(t).
   Summing along any closed walk s -> t -> u -> ... -> s cancels the potentials: total W <= (number of A,B
   rounds) * G. So if the max-plus cycle mean of L_A (x) L_B exceeds G, the pair is UNSAT for every potential
   range. With ord_pair.py's potential range [0, PM] each entry also needs W_A <= gA + PM, W_B <= gB + PM
   (reported separately as "PM").
3. Mirror symmetry. Reversing A's port order while replacing B by its mirror image gives literally the same point
   set: (pa, pb) -> (swap(pa), r(pb)), with r(i) = n - 1 - i applied to both ports. Likewise
   (pa, pb) -> (r(pa), swap(pb)). Composing the two gives the whole-line reflection (r.swap, r.swap). These generate
   a group of order 4, and one pair per orbit is kept. (pa, pb) -> (r(pa), r(pb)) is NOT used: it is not one of
   these maps, and no proof that it preserves the answer is known (audit of PR 143).
   (Checked on the 5/9 self-test: every image of ((5,7),(5,7)) is also FOUND by ord_pair.py.)

usage:  python3 pair_filter.py nA nB G [PM]      -> writes results/pairs-nA-nB-G.json (survivors, one per orbit)
        python3 pair_filter.py selftest
"""
import sys, json, time, os, re
from itertools import combinations
from pysat.solvers import Cadical153
from pysat.formula import IDPool
from ord_pair import Gadget, port_list

VERSION = "2"
NEG = None


def lower_bounds(n, p, q):
    """L[s][t] for one gadget with ports (p, q); None = no bound."""
    pool = IDPool(); G = Gadget(n, 'X', pool); a, b = 0, n - 1
    base = list(G.base)
    for x in G.pe.get((a, b), []):
        for z in G.pe.get(tuple(sorted((p, q))), []): base.append([-x, -z])
    byset = {}
    for e, x in G.ev.items(): byset.setdefault(frozenset(e), []).append(x)
    others = [v for v in range(1, n - 1) if v not in (p, q)]
    S = Cadical153(bootstrap_with=base)
    L = [[None] * 4 for _ in range(4)]
    for s in range(4):
        Sab = [v for v, bit in ((a, s >> 1), (b, s & 1)) if bit]
        for t in range(4):
            forced = [v for v, bit in ((p, t >> 1), (q, t & 1)) if bit]
            # smallest w such that some structure has W[s][t] <= w; w = len(forced) - 1 means "no independent set"
            for w in range(len(forced) - 1, len(forced) + len(others) + 1):
                sel = pool.id(('sel', s, t, w))
                for X in combinations(others, w + 1 - len(forced)):
                    Y = set(X) | set(forced) | set(Sab)
                    S.add_clause([-sel] + [x for tr, xs in byset.items() if tr <= Y for x in xs])
                if S.solve(assumptions=[sel]):
                    L[s][t] = None if w < len(forced) else w
                    break
    S.delete()
    return L


def table(n, cache_dir):
    path = os.path.join(cache_dir, f"lowerbounds-{n}.json")
    if os.path.exists(path):
        with open(path) as f: d = json.load(f)
        if d.get("version") == VERSION: return {tuple(map(int, k.split(','))): v for k, v in d["L"].items()}
    t0 = time.time(); T = {}
    for (p, q) in port_list(n): T[(p, q)] = lower_bounds(n, p, q)
    with open(path, "w") as f:
        json.dump({"version": VERSION, "n": n, "seconds": round(time.time() - t0, 1),
                   "L": {f"{p},{q}": v for (p, q), v in T.items()}}, f)
    return T


def cycle_mean_exceeds(LA, LB, G):
    """True if some closed walk in the A/B boundary graph has total lower bound > (rounds) * G."""
    NEGINF = float('-inf')
    v = lambda x: NEGINF if x is None else x
    M = [[max(v(LA[s][t]) + v(LB[t][u]) for t in range(4)) for u in range(4)] for s in range(4)]
    P = [row[:] for row in M]
    for k in range(1, 5):
        if any(P[i][i] > k * G for i in range(4)): return True
        P = [[max(P[i][m] + M[m][j] for m in range(4)) for j in range(4)] for i in range(4)]
    return False


def pm_violated(L, g, PM):
    return any(x is not None and x > g + PM for row in L for x in row)


def r(n, pq): return (n - 1 - pq[0], n - 1 - pq[1])
def sw(pq): return (pq[1], pq[0])


def orbit(nA, nB, pa, pb):
    seen = {(pa, pb)}; todo = [(pa, pb)]
    while todo:
        x, y = todo.pop()
        for z in ((sw(x), r(nB, y)), (r(nA, x), sw(y))):
            if z not in seen: seen.add(z); todo.append(z)
    return seen


def survivors(nA, nB, G, PM=6, cache_dir=None):
    cache_dir = cache_dir or os.path.join(os.path.dirname(os.path.abspath(__file__)), "results")
    TA = table(nA, cache_dir); TB = TA if nB == nA else table(nB, cache_dir)
    gA = G // 2; gB = G - gA
    pairs = [(pa, pb) for pa in port_list(nA) for pb in port_list(nB)]
    stats = {"pairs": len(pairs), "cycle_unsat": 0, "pm_unsat": 0, "symmetric_copy": 0}
    keep = []; done = set()
    for (pa, pb) in pairs:
        if (pa, pb) in done: continue
        orb = orbit(nA, nB, pa, pb)
        if nA == nB: orb |= {(y, x) for x, y in orb}   # ord_pair.py treats (pa, pb) and (pb, pa) as one case
        done |= orb
        if cycle_mean_exceeds(TA[pa], TB[pb], G): stats["cycle_unsat"] += len(orb & set(pairs)); continue
        if pm_violated(TA[pa], gA, PM) or pm_violated(TB[pb], gB, PM): stats["pm_unsat"] += len(orb & set(pairs)); continue
        keep.append((pa, pb)); stats["symmetric_copy"] += len(orb & set(pairs)) - 1
    # orbits already settled (UNSAT) by earlier unfiltered ord_pair.py logs with the same nA, nB, G, PM
    logdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "logs")
    solved = set()
    for fn in sorted(os.listdir(logdir)) if os.path.isdir(logdir) else []:
        if not fn.startswith(f"pair-{nA}-{nB}-{G}-"): continue
        txt = open(os.path.join(logdir, fn)).read()
        if f'"PM": {PM},' not in txt: continue
        for m in re.finditer(r"portsA=\((\d+), (\d+)\) portsB=\((\d+), (\d+)\) -> UNSAT", txt):
            a, b, c, d = map(int, m.groups()); solved.add(((a, b), (c, d)))
    before = len(keep)
    keep = [k for k in keep if not (orbit(nA, nB, *k) | ({(y, x) for x, y in orbit(nA, nB, *k)} if nA == nB else set())) & solved]
    stats["already_unsat_in_logs"] = before - len(keep)
    stats["survivors"] = len(keep)
    return keep, stats


def selftest():
    from ord_pair import search
    ok = True
    # the 5/9 pair must survive the filter at G = 10 (it is FOUND), and every mirror image of it must be FOUND too
    keep, st = survivors(11, 11, 10)
    orb = orbit(11, 11, (5, 7), (5, 7))
    ok &= any(k in orb or (k[1], k[0]) in orb for k in keep)
    for pa, pb in sorted(orb):
        ok &= search(11, 11, 10, None, pairs=[(pa, pb)])['FOUND'] == 1
    print("SELFTEST", "PASS" if ok else "FAIL", "pair_filter", VERSION, json.dumps(st))
    return ok


if __name__ == "__main__":
    if sys.argv[1] == "selftest": sys.exit(0 if selftest() else 1)
    nA, nB, G = map(int, sys.argv[1:4]); PM = int(sys.argv[4]) if len(sys.argv) > 4 else 6
    t0 = time.time(); keep, st = survivors(nA, nB, G, PM)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results", f"pairs-{nA}-{nB}-{G}.json")
    with open(out, "w") as f:
        json.dump({"version": VERSION, "nA": nA, "nB": nB, "G": G, "PM": PM, **st,
                   "seconds": round(time.time() - t0, 1), "pairs": keep}, f)
    print(json.dumps({"version": VERSION, "nA": nA, "nB": nB, "G": G, "PM": PM, **st,
                      "seconds": round(time.time() - t0, 1), "out": os.path.relpath(out)}))
