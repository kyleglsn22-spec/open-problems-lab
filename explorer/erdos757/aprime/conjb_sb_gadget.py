"""REPLACE for (S-b) at piece slack 5 (GAD.md §G10): CP-SAT search for a gadget on the doors D plus exactly P new
points, with base b. Constraints as in conjb_sb_replace.py (profile (b, b, b+1), each edge at most one door,
e_G[S] <= |S - D|, G plus the door edge sparse, linear, F7/Q8-free, 3P + e - 9b <= 8, every new point used), plus the
A' cut 9b <= 3P + e_F on the door-free part F. F7/Q8-freeness is added lazily: each copy found is cut and the model
is solved again (CEGAR). Degrees of new points are sorted (symmetry).
usage: python3 conjb_sb_gadget.py P b TIME_LIMIT_SECONDS
"""
import itertools, sys
from ortools.sat.python import cp_model
P = int(sys.argv[1]); b = int(sys.argv[2])
D = [0, 1, 2]; NEW = list(range(3, 3 + P)); V = D + NEW
cand = [e for e in itertools.combinations(V, 3) if sum(1 for v in e if v in D) <= 1]
m = cp_model.CpModel()
x = {e: m.NewBoolVar(str(e)) for e in cand}
u = {v: m.NewBoolVar(f"u{v}") for v in NEW}
for e in cand:
    for v in e:
        if v in u: m.AddImplication(x[e], u[v])
for v in NEW: m.Add(sum(x[e] for e in cand if v in e) >= 1).OnlyEnforceIf(u[v])
# all P new points used (smaller P were run separately); degrees of new points non-increasing (symmetry)
for v in NEW: m.Add(u[v] == 1)
dg = {v: sum(x[e] for e in cand if v in e) for v in NEW}
for a_, c_ in zip(NEW, NEW[1:]): m.Add(dg[a_] >= dg[c_])
# A' on the door-free part F (tau(F) = b, F in Q on at most P points): 9b <= 3P + e_F
m.Add(9 * b <= 3 * P + sum(x[e] for e in cand if not set(e) & set(D)))
# linearity incl door edge
for e, f in itertools.combinations(cand, 2):
    if len(set(e) & set(f)) >= 2: m.Add(x[e] + x[f] <= 1)
# sparsity across doors: e_G[S] <= |S - D| for all S; also gadget + door edge sparse (implied for |S|>=2? check separately)
for r in range(1, len(V) + 1):
    for S in itertools.combinations(V, r):
        Ss = set(S); es = [x[e] for e in cand if set(e) <= Ss]
        if not es: continue
        nn = sum(1 for v in S if v not in D)
        m.Add(sum(es) <= nn)
        # gadget + door edge sparse
        de = 1 if set(D) <= Ss else 0
        if len(S) >= 2: m.Add(sum(es) + de <= len(S) - 2)
def hit(e, Z): return bool(set(e) & set(Z))
# profile: with door set Dp, min new points = b+1 if |Dp|=1, b if |Dp|>=2
for Dp in [(0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)]:
    need = b + 1 if len(Dp) == 1 else b
    # no cover with need-1 new points
    for Z in itertools.combinations(NEW, need - 1):
        T = set(Dp) | set(Z)
        m.AddBoolOr([x[e] for e in cand if not hit(e, T)])
    # some cover with need new points (among used points)
    ws = []
    for Z in itertools.combinations(NEW, need):
        T = set(Dp) | set(Z); w = m.NewBoolVar("")
        for e in cand:
            if not hit(e, T): m.AddImplication(w, x[e].Not())
        ws.append(w)
    m.AddBoolOr(ws)
F7 = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
Q8 = [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]
door = tuple(D)
def find_copy(E):
    """Edges of one F7 or Q8 copy inside E (E includes the door edge), or None. Exact search over point maps."""
    es = set(frozenset(e) for e in E); pts = sorted(set(v for e in E for v in e))
    inc = {v: [e for e in E if v in e] for v in pts}
    for conf, k in ((F7, 7), (Q8, 8)):
        cinc = [[e for e in conf if v in e] for v in range(k)]
        asg = [None] * k
        def bt(i, used):
            if i == k: return True
            for p in pts:
                if p in used or len(inc[p]) < len(cinc[i]): continue
                asg[i] = p
                if all(frozenset(asg[x] for x in e) in es for e in cinc[i] if all(asg[x] is not None for x in e)):
                    if bt(i + 1, used | {p}): return True
                asg[i] = None
            return False
        if bt(0, frozenset()): return [tuple(sorted(asg[x] for x in e)) for e in conf]
    return None
W = 3 * sum(u.values()) + sum(x.values())
m.Add(W - 9 * b <= 8)
import time
t0 = time.time(); it = 0
while True:
    it += 1
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = max(10.0, float(sys.argv[3]) - (time.time() - t0)); sol.parameters.num_workers = 4
    r = sol.Solve(m)
    if r not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        print(P, b, sol.StatusName(r), "after", it, "rounds", round(time.time() - t0), "s", flush=True); break
    E = [e for e in cand if sol.Value(x[e])]
    cp = find_copy(E + [door])
    if cp is None:
        print(P, b, "GADGET FOUND", "value", sol.Value(W) - 9 * b, "edges", E, flush=True); break
    m.AddBoolOr([x[e].Not() for e in cp if e != door])
