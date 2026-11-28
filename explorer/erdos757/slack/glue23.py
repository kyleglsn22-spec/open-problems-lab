"""Test for a 23-point (4,5)-set with largest Sidon subset 13 (13/23 < 4/7), built by gluing a 14-point
slack-0 block and a 12-point block (10 progressions, tau = 5) along a shared progression.
n = 14 + 12 - 3 = 23, m = 12 + 10 - 1 = 21, and tau = 10 iff no transversal pattern on the shared progression is
cheap on both sides. Input: blocks.py (14-point blocks), blocks12.json (12-point blocks from enum12.py)."""
import json, itertools, sys, hashlib
from blocks import BLOCKS, aps, is45, tau

SUBS = [s for s in itertools.product((0, 1), repeat=3) if any(s)]


def profile(A):
    """For each progression e of A (as an ordered triple of values) and each nonempty S of e:
    min size of a transversal T of A's progression hypergraph with T ∩ e = S."""
    A = sorted(A); n = len(A); idx = {v: i for i, v in enumerate(A)}
    E = [tuple(idx[v] for v in e) for e in aps(A)]
    masks = [sum(1 << v for v in e) for e in E]
    trans = [T for T in range(1 << n) if all(T & m for m in masks)]
    out = {}
    for e, ev in zip(E, aps(A)):
        best = {}
        for T in trans:
            s = tuple((T >> v) & 1 for v in e); c = bin(T).count("1")
            if c < best.get(s, 99): best[s] = c
        out[ev] = best
    return out


def wl_hash(A):
    A = sorted(A); idx = {v: i for i, v in enumerate(A)}
    E = [tuple(idx[v] for v in e) for e in aps(A)]
    col = [0] * len(A)
    for _ in range(4):
        new = []
        for v in range(len(A)):
            sig = sorted((e.index(v) == 1, tuple(sorted(col[u] for u in e if u != v))) for e in E if v in e)
            new.append(hash((col[v], tuple(sig))))
        col = new
    return hash(tuple(sorted(col)))


if __name__ == "__main__":
    raw = json.load(open("blocks12.json"))
    reps = {}
    for r in raw: reps.setdefault(wl_hash(r["set"]), r["set"])
    print("12-point structures:", len(raw), "distinct (WL hash) types:", len(reps), flush=True)
    P14 = {k: profile(A) for k, A in BLOCKS.items()}
    hits = 0; cands = 0
    for h, B in reps.items():
        PB = profile(B)
        for name, A in BLOCKS.items():
            for e, pe in P14[name].items():
                for f, pf in PB.items():
                    for flip in (0, 1):
                        val = min(pe.get(s, 99) + pf.get(s[::-1] if flip else s, 99) - sum(s) for s in SUBS)
                        if val >= 10:
                            cands += 1
                            a, _, c = e; a2, _, c2 = f; num, den = c - a, c2 - a2
                            img = [a * den + ((c2 - x) if flip else (x - a2)) * num for x in B]
                            U = sorted(set(x * den for x in A) | set(img))
                            if len(U) == 23 and is45(U):
                                E = aps(U); t = tau(23, E)
                                print("VALID", name, e, f, flip, "n", len(U), "m", len(E), "tau", t, U, flush=True)
                                if t >= 10: hits += 1
    print("abstract candidates:", cands, "valid 23-point sets with tau>=10:", hits)
