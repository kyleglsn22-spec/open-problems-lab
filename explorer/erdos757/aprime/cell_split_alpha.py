"""Split a cell25 cell into slices of ext inputs and run the shape (alpha) scan slice by slice (seat 36).

The engine (cell25/engine.py) builds, for each branch (d, tp), a list of ext inputs (a vertex of max degree d is added
back to a union of smaller-cell members) and stores every raw HIT line in a temp file, which for the (20,17,8) cell
exceeded 19 GB. Here the SAME inputs are produced (same code path, sub-cells read from the cache) but run in slices of
K inputs; each slice's HIT lines are de-duplicated into a small cell file, scanned with atom3c_alpha_cells.py, and
deleted. A class can appear in several slices, so counts are per slice (with cross-slice multiplicity).

Add --noscan to only collect the classes into union_n_m_t_D.txt (used to check the split against a full cell).

usage: CELLS=dir EXT=path/ext python3 cell_split_alpha.py n m t D plan
       CELLS=dir EXT=path/ext python3 cell_split_alpha.py n m t D run d tp K [first_slice last_slice] [--keep]
"""
import os, sys, time, json, subprocess, itertools, math
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "cell25"))
args = sys.argv[1:]
n, m, t, D = map(int, args[:4]); mode = args[4]
sys.argv = [sys.argv[0]]
import engine as E

NPROC = E.NPROC
ALPHA = os.path.join(HERE, "atom3c_alpha_cells.py")


def branch_inputs(d, tp):
    Sp = 3 * (n - 1) + 2 * (m - d) - 11 * tp
    if Sp < 0 or tp < 0: return Sp, [], 0
    decs = E.decompositions(n - 1, m - d, Sp)
    inputs = []
    for dec in decs:
        groups = {}
        for c in dec: groups[c] = groups.get(c, 0) + 1
        gl = []
        for typ, k in sorted(groups.items()):
            cls = E.cell(typ[0], typ[1], typ[2], d)
            gl.append((typ, cls, list(itertools.combinations_with_replacement(range(len(cls)), k))))
        for combo in itertools.product(*[g[2] for g in gl]):
            es = []; off = 0
            for (typ, cls, _), idxs in zip(gl, combo):
                for i in idxs:
                    es += [tuple(v + off for v in e) for e in cls[i]]; off += typ[0]
            assert off == n - 1
            inputs.append("%d " % len(es) + " ".join("%d %d %d" % e for e in es))
    return Sp, inputs, len(decs)


def branches():
    return [(d, tp) for d in range(max(1, math.ceil(3 * m / n)), D + 1) for tp in (t - 1, t)
            if not (3 * (n - 1) + 2 * (m - d) - 11 * tp < 0 or tp < 0)]


if mode == "plan":
    for d, tp in branches():
        Sp, inp, nd = branch_inputs(d, tp)
        print("BRANCH d=%d tp=%d S'=%d decompositions=%d inputs=%d" % (d, tp, Sp, nd, len(inp)), flush=True)
elif mode == "run":
    d, tp, K = int(args[5]), int(args[6]), int(args[7])
    rest = [a for a in args[8:] if not a.startswith("--")]
    keep = "--keep" in args
    Sp, inputs, nd = branch_inputs(d, tp)
    ns = (len(inputs) + K - 1) // K
    lo, hi = (int(rest[0]), int(rest[1])) if len(rest) >= 2 else (0, ns)
    hi = min(hi, ns)
    W = os.path.join(E.CELLS, "slice_%d_%d_%d_%d_d%d_tp%d" % (n, m, t, D, d, tp)); os.makedirs(W, exist_ok=True)
    print("BRANCH d=%d tp=%d inputs=%d slices=%d (K=%d) doing %d..%d" % (d, tp, len(inputs), ns, K, lo, hi), flush=True)
    for s in range(lo, hi):
        t0 = time.time(); part = inputs[s * K:(s + 1) * K]
        fns = []; procs = []
        for i in range(NPROC):
            ch = part[i::NPROC]
            if not ch: continue
            fn = os.path.join(W, "in_%d" % i); open(fn, "w").write("\n".join(ch) + "\n"); fns.append(fn)
            procs.append(subprocess.Popen("%s %d %d %d %d %d < %s | grep -a '^HIT ' | sort -u -S 500M -T %s > %s.out"
                                          % (E.EXT, n - 1, tp, t, d, d - 1, fn, W, fn), shell=True,
                                          executable="/bin/bash"))
        for p in procs:
            if p.wait() != 0: raise RuntimeError("ext/pipe failed")
        cf = os.path.join(W, "cell_%d_%d_%d_D%d.txt" % (n, m, t, D))
        os.system("cat %s | sort -u -S 500M -T %s | sed 's/^HIT /C /' > %s.body" % (" ".join(f + ".out" for f in fns), W, cf))
        with open(cf, "w") as f:
            f.write(open(cf + ".body").read()); f.write("INFO {}\n")
        ncls = sum(1 for l in open(cf) if l.startswith("C "))
        t1 = time.time()
        if "--noscan" in args:
            os.system("cat %s.body >> %s" % (cf, os.path.join(E.CELLS, "union_%d_%d_%d_%d.txt" % (n, m, t, D))))
            print("SLICE %d d=%d tp=%d noscan classes %d ext %ds" % (s, d, tp, ncls, t1 - t0), flush=True)
            for f in os.listdir(W):
                if not keep: os.remove(os.path.join(W, f))
            continue
        r = subprocess.run(["python3", ALPHA, cf, str(NPROC)], capture_output=True, text=True)
        out = r.stdout
        for l in out.splitlines():
            if l.startswith("TAU-OK"): print("SLICE %d %s" % (s, l), flush=True)
        summ = [l for l in out.splitlines() if l.startswith("CELLFILE")]
        print("SLICE %d branch d=%d tp=%d inputs %d..%d classes %d | ext %ds scan %ds | %s" % (
            s, d, tp, s * K, s * K + len(part), ncls, t1 - t0, time.time() - t1,
            summ[-1].split("classes", 1)[1].strip() if summ else "NO SUMMARY " + r.stderr[-200:]), flush=True)
        for f in os.listdir(W):
            if not keep: os.remove(os.path.join(W, f))
