"""Try to falsify Conjecture A (9 tau <= 3n + m) and Conjecture B (11 tau <= 3n + 2m) of ../IDEAS.md by
simulated annealing over realisable progression hypergraphs (same moves and realisability test as
../hyper/hsearch.py; only the objective differs: minimise slackA = 3n + m - 9 tau).

usage: python3 anneal_slack.py n steps seed [restarts]
self-test: python3 anneal_slack.py selftest   (slack values of known sets: 0 for the Ma-Tang set, 1 for a 12-point set)
A line starting with {"HIT" means negative slack: a candidate counterexample (mod-p test only; the Auditor must
re-verify it with an explicit integer set before anyone calls it a result).
"""
import json, random, sys, time, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "hyper"))
from hsearch import realizable, alpha, try_add

VERSION = "anneal_slack 1"


def slacks(n, edges):
    t = n - alpha(n, edges); m = len(edges)
    return 3 * n + m - 9 * t, 3 * n + 2 * m - 11 * t, t


def anneal(n, steps, rng, T0=1.5):
    edges = []; cur = slacks(n, edges); best = (cur, [])
    for step in range(steps):
        T = T0 * (1 - step / steps) + 0.05
        r = rng.random(); new = edges[:]
        if edges and r < 0.15: new.pop(rng.randrange(len(new)))
        elif edges and r < 0.55:
            new.pop(rng.randrange(len(new))); new = try_add(n, new, rng)
        else: new = try_add(n, edges, rng)
        if new is None or not realizable(n, new, rng): continue
        s = slacks(n, new)
        # prefer small slackA; tie-break towards more edges so the walk reaches dense structures
        delta = (s[0] - cur[0]) - 0.3 * (len(new) - len(edges))
        if delta <= 0 or rng.random() < pow(2.718281828, -delta / T):
            edges, cur = new, s
            if s[0] < best[0][0]: best = (s, edges[:])
    return best


if __name__ == "__main__":
    if sys.argv[1] == "selftest":
        def E(A):
            A = sorted(A); idx = {v: i for i, v in enumerate(A)}
            return [(idx[a], idx[(a + c) // 2], idx[c]) for a in A for c in A if a < c and (a + c) % 2 == 0 and (a + c) // 2 in idx]
        mt = [0, 136, 200, 243, 246, 249, 272, 286, 298, 323, 400, 528, 596, 1056]
        a12 = [0, 92, 95, 107, 119, 184, 188, 190, 238, 261, 284, 384]
        ok = slacks(14, E(mt))[:2] == (0, 0) and slacks(12, E(a12))[:2] == (1, 1) and realizable(14, E(mt), random.Random(0))
        print("SELFTEST PASS" if ok else "SELFTEST FAIL", VERSION); sys.exit(0)
    n, steps, seed = map(int, sys.argv[1:4]); restarts = int(sys.argv[4]) if len(sys.argv) > 4 else 10
    rng = random.Random(seed); t0 = time.time(); overall = None
    for rep in range(restarts):
        (sA, sB, t), E = anneal(n, steps, rng)
        rec = dict(n=n, rep=rep, m=len(E), tau=t, slackA=sA, slackB=sB, edges=E)
        if overall is None or sA < overall["slackA"]: overall = rec
        if sA < 0 or sB < 0: print(json.dumps({"HIT": rec}), flush=True)
        print(json.dumps({k: v for k, v in rec.items() if k != "edges"}), flush=True)
    print(json.dumps(dict(version=VERSION, n=n, steps=steps, seed=seed, restarts=restarts,
                          seconds=round(time.time() - t0), best=overall)), flush=True)
