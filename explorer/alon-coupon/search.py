#!/usr/bin/env python3
"""Alon coupon-collector, d = 2: which 2-regular graph on n vertices maximizes cc(G)?

A 2-regular graph is a disjoint union of cycles, so it is a partition of n into parts >= 3.
For each n in the requested range this script computes cc(G) for every such graph and prints
the ranking as JSON. cc is the expected number of steps of Alon's covering process (sample a
vertex uniformly; if it has uncovered neighbours, cover one of them uniformly), computed by the
same first-step recursion as the Lean proof (ALON-1, Lab/AlonCoupon/Basic.lean):
E(S) = (n + sum_{v in A(S)} sum_{u in N(v)\\S} E(S+u)/|N(v)\\S|) / |A(S)|, E(V) = 0.

Floats are used for the ranking; the top 3 graphs for each n are then recomputed exactly
with fractions (only when n <= 14, because exact arithmetic is slow).

Usage:  python3 search.py --selftest
        python3 search.py --nmin 10 --nmax 14 > logs/n10-14.json
"""
import argparse, json, sys, time
from fractions import Fraction

VERSION = "alon-d2-search 1.0"


def partitions(n, mn=3):
    if n == 0:
        yield []
        return
    for p in range(mn, n + 1):
        for rest in partitions(n - p, p):
            yield [p] + rest


def nbrs_of(parts):
    N, off = [], 0
    for p in parts:
        for i in range(p):
            N.append(((off + (i - 1) % p), (off + (i + 1) % p)))
        off += p
    return N


def nbrs_of_edges(n, edges):
    N = [set() for _ in range(n)]
    for a, b in edges:
        N[a].add(b); N[b].add(a)
    return [tuple(s) for s in N]


def cc(n, N, exact=False):
    full = (1 << n) - 1
    one = Fraction(1) if exact else 1.0
    E = [0] * (1 << n)
    nb = [[1 << u for u in N[v]] for v in range(n)]
    # process states in decreasing popcount order: iterate masks from full down works since
    # every successor S | (1<<u) is numerically larger than S.
    for S in range(full - 1, -1, -1):
        tot = 0 * one
        act = 0
        for v in range(n):
            unc = [b for b in nb[v] if not S & b]
            if unc:
                act += 1
                k = len(unc)
                s = 0 * one
                for b in unc:
                    s += E[S | b]
                tot += s / k
        E[S] = (n * one + tot) / act
    return E[0]


def selftest():
    K3 = [(a, b) for blk in range(3) for a in range(3 * blk, 3 * blk + 3)
          for b in range(a + 1, 3 * blk + 3)]
    K4 = [(a, b) for blk in range(4) for a in range(3 * blk, 3 * blk + 3)
          for b in range(a + 1, 3 * blk + 3)]
    checks = [
        ("3K3", cc(9, nbrs_of_edges(9, K3), True), Fraction(11167019, 705600)),
        ("C4+C5", cc(9, nbrs_of([4, 5]), True), Fraction(1083500084269, 67212633600)),
        ("3C4 (Deng-Wang eq. 24)", cc(12, nbrs_of([4, 4, 4]), True), Fraction(390968681, 16200000)),
        ("4K3 (Deng-Wang eq. 25)", cc(12, nbrs_of_edges(12, K4), True), Fraction(222738867019, 9685021500)),
    ]
    ok = all(a == b for _, a, b in checks)
    for name, a, b in checks:
        print(f"{name}: {a} {'ok' if a == b else 'MISMATCH, expected ' + str(b)}", file=sys.stderr)
    print(("SELFTEST PASS " if ok else "SELFTEST FAIL ") + VERSION)
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--nmin", type=int)
    ap.add_argument("--nmax", type=int)
    a = ap.parse_args()
    if a.selftest:
        sys.exit(0 if selftest() else 1)
    out = {"version": VERSION, "results": []}
    for n in range(a.nmin, a.nmax + 1):
        t = time.time()
        rows = sorted(((cc(n, nbrs_of(p)), p) for p in partitions(n)), reverse=True)
        top = []
        for val, p in rows[:3]:
            r = {"cycles": p, "cc": val}
            if n <= 14:
                f = cc(n, nbrs_of(p), True)
                r["cc_exact"] = f"{f.numerator}/{f.denominator}"
            top.append(r)
        out["results"].append({"n": n, "graphs": len(rows), "top3": top,
                               "all": [{"cycles": p, "cc": v} for v, p in rows],
                               "seconds": round(time.time() - t, 1)})
        print(f"n={n} done in {time.time() - t:.0f}s, best {rows[0][1]}", file=sys.stderr)
    json.dump(out, sys.stdout, indent=1)


if __name__ == "__main__":
    main()
