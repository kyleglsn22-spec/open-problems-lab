"""One full feasible c-profile for every case that survives conjb_doorlp.py lg, at each feasible piece slack,
and whether the case survives without exempt triples and/or without pair-forced links (c({i}) = 0 for all i).
Requested by the idea seat to see which extra information (pair geometry, forcedness) a sharper lemma must use.
usage: python3 conjb_doorlp_witness.py
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import conjb_doorlp as M

F7_T5 = [(1, 2, 3, 4, 5), (1, 2, 3, 4, 6), (1, 2, 3, 5, 6), (1, 2, 4, 5, 6), (1, 3, 4, 5, 6), (2, 3, 4, 5, 6)]
CASES = [("F7", u) for u in F7_T5] + [("F7", (1, 2, 3, 4, 5, 6)), ("Q8", (0, 1, 2, 3, 4, 7))]


def fmt(U): return "{" + ",".join(map(str, U)) + "}"


for name, used in CASES:
    E, n, W = (M.F7, 7, 26) if name == "F7" else (M.Q8, 8, 30)
    a = {D: W - 9 * M.tau_with(n, E, D) for D in M.subsets(used)}
    parts = [list(used)]
    print(f"=== {name} doors {used}, one piece")
    svals = [s for s in range(0, 30) if M.feasible(used, parts, a, {0: s}, tripod=True, lg=True) is not None]
    print(f"feasible piece slacks: {svals}")
    for s in svals:
        w = M.feasible(used, parts, a, {0: s}, tripod=True, lg=True, full=True)
        c = {U: v for (j, U), v in w["c"].items()}
        print(f"-- s = {s}")
        for k in range(1, len(used) + 1):
            row = [f"{fmt(U)}:{c[U]}" for U in M.subsets(used) if len(U) == k]
            print(f"   c, |U|={k}: " + " ".join(row))
        full = tuple(used)
        forced_leaves = [i for i in used if c[tuple(x for x in used if x != i)] == c[full]]
        print(f"   pair-forced links (c({{i}}) = 1): {[i for i in used if c[(i,)] == 1]}")
        print(f"   forced leaves in R_V, V = all links: {forced_leaves}")
        print(f"   exempt triples chosen: {w['exempt'][0]}")
        tight = []
        for D in M.subsets(used):
            UJ = tuple(i for i in used if i not in D)
            val = a[D] + s + len(used) - 9 * c[UJ]
            if val == -2: tight.append(fmt(D))
        print(f"   door sets D'' at the bound -2: {' '.join(tight)}")
    for lab, kw in (("no exempt triples", dict(no_exempt=True)), ("no pair-forced links", dict(no_pair_forced=True)),
                    ("neither", dict(no_exempt=True, no_pair_forced=True))):
        ok = [s for s in svals if M.feasible(used, parts, a, {0: s}, tripod=True, lg=True, **kw) is not None]
        print(f"   with {lab}: feasible slacks {ok}")
