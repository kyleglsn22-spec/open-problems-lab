#!/usr/bin/env python3
"""Helper chunks for the max-assortativity problem.  Prints one JSON line per unit to the log
(append mode, resumable: units already in the log are skipped).

  python3 run_chunk.py selftest
  python3 run_chunk.py plaw  --tau 2.5 --log logs/plaw-tau2.5-A.jsonl
  python3 run_chunk.py plaw  --tau 2.5 --ns 30000 --seeds 10 --log logs/plaw-tau2.5-B.jsonl
  python3 run_chunk.py allseq --n 12 --shard 3 --of 8 --log logs/allseq-n12-s3of8.jsonl

plaw   : for n in --ns (default 1000,3000,10000) and seeds 0..(--seeds)-1, sample a power-law degree sequence
         (P(k) ~ k^-tau, k >= 2, capped at n-1), compute the EXACT maximum assortativity (degree-class
         integer program, explicit graph rebuilt and checked) and the closed-form rank bound.
allseq : every graphical degree sequence of length n with all degrees >= 1 (sharded by index mod K):
         exact maximum vs rank bound; keeps summary stats and the 20 largest gaps.
"""
import sys, os, json, time, random, argparse, platform
import numpy as np, networkx as nx
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # so `python3 -I` (no script dir on sys.path since 3.11) still finds maxr
from maxr import max_assortativity, rank_bound, selftest as core_selftest, VERSION, r_from_S, solve_jdm

def plaw_seq(n, tau, kmin, rng):
    while True:
        ds = [min(n - 1, int(kmin * (1 - rng.random()) ** (-1 / (tau - 1)))) for _ in range(n)]
        if sum(ds) % 2: ds[ds.index(min(ds))] += 1
        if nx.is_graphical(ds): return ds

def done_units(log):
    s = set()
    if os.path.exists(log):
        for l in open(log):
            try: s.add(json.loads(l).get("unit"))
            except Exception: pass
    return s

def emit(log, obj):
    with open(log, "a") as f: f.write(json.dumps(obj) + "\n")
    print(json.dumps(obj), flush=True)

def run_plaw(a):
    done = done_units(a.log)
    for n in map(int, a.ns.split(",")):
        for seed in range(a.seeds):
            unit = f"tau{a.tau}-n{n}-s{seed}"
            if unit in done: continue
            t = time.time()
            ds = plaw_seq(n, a.tau, 2, random.Random(f"{a.tau}-{n}-{seed}"))
            rb = rank_bound(ds)
            rec = dict(unit=unit, tau=a.tau, n=n, seed=seed, m=sum(ds) // 2, dmax=max(ds),
                       classes=len(set(ds)), r_rank_bound=rb)
            try:
                out, _, _ = max_assortativity(ds, time_limit=a.time_limit)
                rec.update(r_max=out["r_max"], r_lp_upper=out["r_lp_upper"], mip=out["mip_status"][:60])
            except Exception as e:
                lp = solve_jdm(ds, integral=False)
                rec.update(r_max=None, r_lp_upper=r_from_S(ds, lp[3]), error=str(e)[:100])
            rec.update(seconds=round(time.time() - t, 2), version=VERSION)
            emit(a.log, rec)

def seqs(n):
    """non-increasing sequences d_1>=...>=d_n>=1, d_1<=n-1, even sum, graphical."""
    def rec(prefix, maxv, left):
        if left == 0:
            if sum(prefix) % 2 == 0 and nx.is_graphical(prefix): yield list(prefix)
            return
        for v in range(maxv, 0, -1):
            prefix.append(v); yield from rec(prefix, v, left - 1); prefix.pop()
    yield from rec([], n - 1, n)

def run_allseq(a):
    unit = f"allseq-n{a.n}-s{a.shard}of{a.of}"
    if unit in done_units(a.log): print("already done"); return
    t = time.time(); cnt = 0; tight = 0; gaps = []; minr = (9, None)
    for idx, ds in enumerate(seqs(a.n)):
        if idx % a.of != a.shard or len(set(ds)) < 2: continue
        out, _, _ = max_assortativity(ds, time_limit=60)
        rb = rank_bound(ds); g = rb - out["r_max"]
        assert g > -1e-9, (ds, rb, out)
        cnt += 1; tight += g < 1e-9
        gaps.append((round(g, 9), ds, round(out["r_max"], 9)))
        if out["r_max"] < minr[0]: minr = (out["r_max"], ds)
        if len(gaps) > 200: gaps.sort(reverse=True); gaps = gaps[:20]
    gaps.sort(reverse=True)
    emit(a.log, dict(unit=unit, n=a.n, sequences=cnt, bound_exact=tight, top_gaps=gaps[:20],
                     min_rmax=minr, seconds=round(time.time() - t, 1), version=VERSION))

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "selftest":
        core_selftest()
        ds = [d for _, d in nx.barabasi_albert_graph(1000, 3, seed=0).degree()]
        out, _, _ = max_assortativity(ds)
        assert abs(out["r_max"] - 0.289863678) < 1e-6, out
        print(f"SELFTEST PASS {VERSION}: BA(1000,3,seed=0) r_max = {out['r_max']:.6f}; "
              f"python {platform.python_version()}, scipy/HiGHS ok")
        sys.exit()
    p = argparse.ArgumentParser(); p.add_argument("mode"); p.add_argument("--tau", type=float)
    p.add_argument("--ns", default="1000,3000,10000"); p.add_argument("--seeds", type=int, default=20)
    p.add_argument("--n", type=int); p.add_argument("--shard", type=int); p.add_argument("--of", type=int)
    p.add_argument("--log", required=True); p.add_argument("--time-limit", type=float, default=900)
    a = p.parse_args()
    os.makedirs(os.path.dirname(a.log) or ".", exist_ok=True)
    {"plaw": run_plaw, "allseq": run_allseq}[a.mode](a)
