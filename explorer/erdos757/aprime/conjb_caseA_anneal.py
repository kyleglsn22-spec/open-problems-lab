"""CONJB Theorem I case (A): anneal over near-cubic circuits, maximising tau (idea seat request, on-call 42).

Objects: linear 3-graphs Z on n = 9k + 2 points with n - 1 edges, every point of degree 3 except three points
("doors") of degree 2, Z a circuit of the count matroid (every proper point set S has e[S] <= |S| - 2), F7-free and
Q8-free. Case (A) of CONJB Theorem I is exactly such a Z with tau(Z) = 4k + 1 (slack -2). tau(Z) = 4k is the
extremal value (slack 7).

Moves: swap one point between two edges (keeps the degree sequence). A move is kept only if the result is linear, a
circuit, F7-free and Q8-free. Metropolis on tau, tie-break on fewer minimum transversals (counted up to a cap).
Sparsity is tested with the (1,2) hypergraph pebble game (Streinu-Theran): Z is a circuit iff, adding its edges in
any order, only the last edge is rejected and the pebble search for it reaches every point.
usage: python3 conjb_caseA_anneal.py n steps seed [dumpfile: every distinct tau = 4k state is appended]
"""
import random, sys, itertools
from ortools.sat.python import cp_model


def pebble_circuit(n, E):
    peb = [1] * n
    tail = {}                      # accepted edge index -> its tail point
    out = [[] for _ in range(n)]   # point -> accepted edges with that tail

    def find(v, blocked):
        # DFS from v along out-edges for a free pebble at a point not in blocked; reverse the path if found.
        seen = {v}; stack = [(v, None)]; parent = {}
        order = [v]
        while stack:
            w, _ = stack.pop()
            for ei in out[w]:
                for y in E[ei]:
                    if y == w or y in seen: continue
                    seen.add(y); parent[y] = (w, ei)
                    if peb[y] and y not in blocked:
                        # reverse path y -> ... -> v
                        peb[y] = 0; cur = y
                        while cur != v:
                            pw, pe = parent[cur]
                            out[pw].remove(pe); out[cur].append(pe); tail[pe] = cur; cur = pw
                        peb[v] = 1
                        return True, seen
                    stack.append((y, None))
        return False, seen

    for idx, e in enumerate(E):
        reach = set()
        ok = True
        for i, v in enumerate(e):
            if peb[v]: continue
            blocked = set(x for x in e if x != v and peb[x])
            got, seen = find(v, blocked)
            reach |= seen
            if not got: ok = False
        if ok and all(peb[v] for v in e):
            v = e[0]; peb[v] = 0; tail[idx] = v; out[v].append(idx)
        else:
            if idx != len(E) - 1: return False
            # closure of the rejected last edge: points reachable from its points
            reach = set(e); st = list(e)
            while st:
                w = st.pop()
                for ei in out[w]:
                    for y in E[ei]:
                        if y not in reach: reach.add(y); st.append(y)
            return len(reach) == n
    return False  # all accepted: not dependent


def linear(E):
    seen = set()
    for e in E:
        for p in itertools.combinations(sorted(e), 2):
            if p in seen: return False
            seen.add(p)
    return True


def has_f7_q8(n, E):
    inc = [[] for _ in range(n)]
    for i, e in enumerate(E):
        for v in e: inc[v].append(i)
    es = set(frozenset(e) for e in E)
    # F7: centre c with three edges {c,a1,b1},{c,a2,b2},{c,a3,b3} and two transversal edges
    for c in range(n):
        if len(inc[c]) < 3: continue
        for t in itertools.combinations(inc[c], 3):
            prs = [[x for x in E[i] if x != c] for i in t]
            cnt = 0
            for choice in itertools.product((0, 1), repeat=3):
                tr = frozenset(prs[j][choice[j]] for j in range(3))
                if tr in es: cnt += 1
            if cnt >= 2: return True
    # Q8: twins x, y with three edges each splitting the same 6-set into pairs
    for x in range(n):
        if len(inc[x]) != 3: continue
        prx = [frozenset(v for v in E[i] if v != x) for i in inc[x]]
        six = frozenset().union(*prx)
        if len(six) != 6: continue
        for y in range(x + 1, n):
            if len(inc[y]) != 3 or y in six: continue
            pry = [frozenset(v for v in E[i] if v != y) for i in inc[y]]
            if frozenset().union(*pry) == six and not set(prx) & set(pry): return True
    return False


def tau_count(n, E, cap=200):
    m = cp_model.CpModel(); x = [m.NewBoolVar("") for _ in range(n)]
    for e in E: m.AddBoolOr([x[v] for v in e])
    m.Minimize(sum(x))
    s = cp_model.CpSolver(); s.parameters.num_workers = 1
    s.Solve(m); t = int(s.ObjectiveValue())
    m2 = cp_model.CpModel(); y = [m2.NewBoolVar("") for _ in range(n)]
    for e in E: m2.AddBoolOr([y[v] for v in e])
    m2.Add(sum(y) == t)

    class C(cp_model.CpSolverSolutionCallback):
        def __init__(s_): super().__init__(); s_.k = 0
        def on_solution_callback(s_):
            s_.k += 1
            if s_.k >= cap: s_.StopSearch()
    s2 = cp_model.CpSolver(); s2.parameters.enumerate_all_solutions = True; s2.parameters.num_workers = 1
    cb = C(); s2.Solve(m2, cb)
    return t, cb.k


def ok(n, E):
    return linear(E) and pebble_circuit(n, E) and not has_f7_q8(n, E)


def random_start(n, rng):
    # configuration model with degree sequence, then repair by point swaps minimising a defect count
    deg = [3] * n
    for d in rng.sample(range(n), 3): deg[d] = 2
    while True:
        stubs = [v for v in range(n) for _ in range(deg[v])]; rng.shuffle(stubs)
        E = [tuple(stubs[3 * i:3 * i + 3]) for i in range(n - 1)]
        if all(len(set(e)) == 3 for e in E): break

    def defect(E):
        if any(len(set(e)) < 3 for e in E): return 10 ** 6
        d = 0; seen = {}
        for e in E:
            for p in itertools.combinations(sorted(e), 2):
                seen[p] = seen.get(p, 0) + 1
        d += sum(c - 1 for c in seen.values())
        if d == 0:
            if not pebble_circuit(n, E): d += 1
            elif has_f7_q8(n, E): d += 1
        return d
    cur = defect(E); it = 0
    while cur > 0 and it < 200000:
        it += 1
        i, j = rng.sample(range(len(E)), 2); a = rng.randrange(3); b = rng.randrange(3)
        F = list(E); ei = list(F[i]); ej = list(F[j]); ei[a], ej[b] = ej[b], ei[a]
        F[i], F[j] = tuple(ei), tuple(ej)
        dd = defect(F)
        if dd <= cur or rng.random() < 0.05: E, cur = F, dd
    return E if cur == 0 else None


def main():
    n, steps, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    k = (n - 2) // 9; rng = random.Random(seed)
    E = None
    while E is None: E = random_start(n, rng)
    t, c = tau_count(n, E); best = (t, -c, list(E)); T = 0.6
    dump = open(sys.argv[4], "a") if len(sys.argv) > 4 else None; dumped = set()
    for step in range(steps):
        i, j = rng.sample(range(len(E)), 2); a = rng.randrange(3); b = rng.randrange(3)
        F = list(E); ei = list(F[i]); ej = list(F[j]); ei[a], ej[b] = ej[b], ei[a]
        if len(set(ei)) < 3 or len(set(ej)) < 3: continue
        F[i], F[j] = tuple(ei), tuple(ej)
        if not ok(n, F): continue
        t2, c2 = tau_count(n, F)
        delta = (t2 - t) + 0.02 * (c - c2) / max(c, 1)
        if delta >= 0 or rng.random() < 2.718 ** (delta / T):
            E, t, c = F, t2, c2
            if t == 4 * k and dump is not None:
                key = tuple(sorted(tuple(sorted(e)) for e in E))
                if key not in dumped: dumped.add(key); dump.write(repr(key) + "\n"); dump.flush()
            if (t, -c) > best[:2]:
                best = (t, -c, list(E))
                print(f"step {step}: tau {t} (4k = {4 * k}), min transversals {c}{'+' if c >= 200 else ''}", flush=True)
        T = max(0.05, T * 0.9997)
    t, negc, E = best
    print(f"BEST n={n} seed={seed}: tau {t}, 4k = {4 * k}, min transversals {-negc}")
    print("edges", sorted(tuple(sorted(e)) for e in E))
    print("doors", [v for v in range(n) if sum(v in e for e in E) == 2])


if __name__ == "__main__":
    main()
