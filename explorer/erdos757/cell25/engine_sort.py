"""Independent window-cell engine for class C (linear, F7-free, e(S) <= |S|-2), open-problems-lab, Erdős #757.

cell(n, m, t, D) = canonical representatives (one per isomorphism class) of the CONNECTED members X of C with n vertices,
m edges, tau(X) = t and maximum degree <= D.

Recursion (every cell, no direct enumeration): let w be a vertex of maximum degree d, so ceil(3m/n) <= d <= D. G = X - w (delete w
and its d edges, keep all other vertices) lies in C, has n-1 vertices, m-d edges, maximum degree <= d and tau(G) = tp in
{t-1, t}. Each component of G (isolated vertices included) is a connected member of C with at most n-1 vertices, so by
inequality B = I11 (11 tau <= 3n + 2m on C, proved outside for n <= 26: hturcotte1/Erdos-757 certificates L007-L013, NOT audited
by this lab) it has slack 3n_i + 2m_i - 11 tau_i >= 0, and the slacks add up to S' = 3(n-1) + 2(m-d) - 11 tp. So G is a disjoint
union of members of cells with total slack S' (an isolated vertex has slack 3). X is obtained from G by `ext` (ext.cpp):
add w with d disjoint pairs, endpoints of G-degree <= d-1, keep connected members of C with tau = t.
Further guards (theorems): m <= n-2 (sparsity), n <= 2m+1 (connected), 17 tau <= 5n + 3m (Henning-Yeo, Lean-checked in this
lab as Lab/HenningYeo), slack >= 0 (I11, outside).

Usage: python3 engine_sort.py (engine.py with the ext output deduplicated by sort -u under pipefail, so an ext failure still raises; same results, far less disk) n m t D [--nproc K] [--cells DIR] [--dry]
"""
import sys, os, math, itertools, subprocess, time, json

HERE = os.path.dirname(os.path.abspath(__file__))
EXT = os.environ.get("EXT", os.path.join(HERE, "ext"))
CELLS = os.environ.get("CELLS", os.path.join(HERE, "out", "cells"))
NPROC = int(os.environ.get("NPROC", "3"))
MEMO = {}


def slack(n, m, t): return 3 * n + 2 * m - 11 * t


def structural_empty(n, m, t, D):
    """Empty by theorems other than I11: sparsity, connectedness, Henning-Yeo (17 tau <= 5n + 3m, implied on connected
    members of C by the Lean theorem6 form 17 tau <= 4n + 4m + hE together with m <= n - 2), trivial cases."""
    if (n, m, t) == (1, 0, 0): return False
    return m == 0 or t < 1 or t > m or n > 2 * m + 1 or m > n - 2 or 17 * t > 5 * n + 3 * m or D < 1


def guard_empty(n, m, t, D):
    return structural_empty(n, m, t, D) or ((n, m, t) != (1, 0, 0) and slack(n, m, t) < 0)


def pieces(N, S):
    P = []
    for n in range(3, N + 1):
        for m in range(1, n - 1):
            for t in range(1, m + 1):
                s = slack(n, m, t)
                if 0 <= s <= S and not guard_empty(n, m, t, 99): P.append((n, m, t))
    if S >= 3: P.append((1, 0, 0))
    return P


def decompositions(N, M, S):
    P = pieces(N, S); out = []

    def rec(i, n, m, s, ch):
        if n == N and m == M and s == S: out.append(tuple(ch)); return
        if i == len(P): return
        p = P[i]; sp = slack(*p); k = 0
        while n + k * p[0] <= N and m + k * p[1] <= M and s + k * sp <= S:
            rec(i + 1, n + k * p[0], m + k * p[1], s + k * sp, ch + [p] * k); k += 1
    rec(0, 0, 0, 0, [])
    return out


def parse_canon(line):
    parts = line.split(); n, m = int(parts[0]), int(parts[1])
    return n, [tuple(int(x) for x in e.split(".")) for e in parts[2:]]


def path(key): return os.path.join(CELLS, "cell_%d_%d_%d_D%d.txt" % key)


def load(key):
    p = path(key)
    if not os.path.exists(p): return None
    reps, done = [], False
    for l in open(p):
        if l.startswith("C "): reps.append(parse_canon(l[2:])[1])
        elif l.startswith("INFO"): done = True
    return reps if done else None


def save(key, canon_lines, info):
    os.makedirs(CELLS, exist_ok=True)
    tmp = path(key) + ".tmp"
    with open(tmp, "w") as f:
        for c in canon_lines: f.write("C " + c + "\n")
        f.write("INFO " + json.dumps(info) + "\n")
    os.replace(tmp, path(key))


def log(*a): print(*a, flush=True)


def run_ext(inputs, NG, TP, T, d, tag):
    os.makedirs(CELLS, exist_ok=True)
    chunks = [inputs[i::NPROC] for i in range(NPROC)] if len(inputs) >= 20 * NPROC else [inputs]
    procs = []
    for i, ch in enumerate(chunks):
        if not ch: continue
        fn = os.path.join(CELLS, "tmp_%s_%d" % (tag, i))
        with open(fn, "w") as f: f.write("\n".join(ch) + "\n")
        procs.append((fn, subprocess.Popen(["bash", "-o", "pipefail", "-c", "%s %d %d %d %d %d < %s | sort -u -S 3G -T %s > %s.out" % (EXT, NG, TP, T, d, d - 1, fn, CELLS, fn)])))
    hits = set(); tot = {}
    for fn, p in procs:
        if p.wait() != 0: raise RuntimeError("ext failed " + fn)
        for l in open(fn + ".out"):
            if l.startswith("HIT "): hits.add(l[4:].rstrip("\n"))
            elif l.startswith("SUMMARY"):
                for kv in l.split()[1:]:
                    k, v = kv.split("="); v = int(v)
                    tot[k] = max(tot.get(k, 0), v) if k.startswith("max") else tot.get(k, 0) + v
        os.remove(fn); os.remove(fn + ".out")
    return hits, tot


def cell(n, m, t, D, verify=False):
    """verify=True: compute the cell even if its slack is negative (used by verify_i11.py to CHECK I11 at size n,
    assuming it below n); the other guards still apply."""
    key = (n, m, t, D)
    if key in MEMO: return MEMO[key]
    if (n, m, t) == (1, 0, 0): MEMO[key] = [[]]; return MEMO[key]
    if (structural_empty(n, m, t, D) if verify else guard_empty(n, m, t, D)):
        MEMO[key] = []; return []
    r = load(key)
    if r is not None: MEMO[key] = r; return r
    t0 = time.time(); info = {"branches": []}; allhits = set()
    for d in range(max(1, math.ceil(3 * m / n)), D + 1):
        for tp in (t - 1, t):
            Sp = 3 * (n - 1) + 2 * (m - d) - 11 * tp
            if Sp < 0 or tp < 0: continue
            decs = decompositions(n - 1, m - d, Sp)
            inputs = []
            for dec in decs:
                groups = {}
                for c in dec: groups[c] = groups.get(c, 0) + 1
                gl = []
                for typ, k in sorted(groups.items()):
                    cls = cell(typ[0], typ[1], typ[2], d)
                    gl.append((typ, cls, list(itertools.combinations_with_replacement(range(len(cls)), k))))
                for combo in itertools.product(*[g[2] for g in gl]):
                    es = []; off = 0
                    for (typ, cls, _), idxs in zip(gl, combo):
                        for i in idxs:
                            es += [tuple(v + off for v in e) for e in cls[i]]; off += typ[0]
                    assert off == n - 1
                    inputs.append("%d " % len(es) + " ".join("%d %d %d" % e for e in es))
            br = {"d": d, "tp": tp, "Sp": Sp, "decompositions": len(decs), "inputs": len(inputs)}
            if inputs:
                hits, tot = run_ext(inputs, n - 1, tp, t, d, "%d_%d_%d_%d_%d_%d" % (n, m, t, D, d, tp))
                if tot.get("bad_tau", 0): raise RuntimeError("bad_tau %s %s" % (key, br))
                br["ext"] = tot; allhits |= hits
            info["branches"].append(br)
    reps = sorted(allhits)
    info["classes"] = len(reps); info["secs"] = round(time.time() - t0, 1)
    save(key, reps, info)
    log("CELL", key, "classes", len(reps), "secs", info["secs"],
        " ".join("[d=%d tp=%d S=%d decs=%d in=%d hits=%s nodes=%s]" % (b["d"], b["tp"], b["Sp"], b["decompositions"], b["inputs"],
                 b.get("ext", {}).get("hits", 0), b.get("ext", {}).get("nodes", 0)) for b in info["branches"]))
    MEMO[key] = [parse_canon(c)[1] for c in reps]
    return MEMO[key]


if __name__ == "__main__":
    args = sys.argv[1:]
    n, m, t, D = map(int, args[:4])
    res = cell(n, m, t, D)
    print("RESULT", (n, m, t, D), len(res))
