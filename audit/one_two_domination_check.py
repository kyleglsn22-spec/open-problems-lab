#!/usr/bin/env python3
"""Independent check of OT-1 (Erves-Tepeh conjecture, graph H(1) of arXiv:2608.17851).

Builds H(1) from the paper's description (Definition 5, k = 1) using vertex names, compares
it with the edge list in Lab/OneTwoDomination/Basic.lean, and recomputes by plain brute force
over all 2^20 vertex subsets (bitmasks, no pruning):
  * the graph is cubic with 20 vertices,
  * gamma_{1,2}(H(1)) = 13,
  * c_ind(H(1)) = 12 = 20/2 + 2,
so the hypothesis c_ind >= n/2 + 2 holds while gamma_{1,2} > c_ind.
"""
import re
import sys
from pathlib import Path

names = "a1 a2 u01 u02 u03 u11 u12 u13 m1 u21 u22 u23 v1 v2 v3 z1 z2 z3 b1 b2".split()
ix = {s: i for i, s in enumerate(names)}
E = set()


def e(a, b):
    E.add(frozenset((ix[a], ix[b])))


# a1, a2 joined to all of u0^1..u0^3; chains u0^s - u1^s - u2^s; m1 joined to u1^1..u1^3;
# triangle u2^1 u2^2 v1; triangle u2^3 v2 v3; b1, b2 joined to z1..z3; v_s - z_s.
for a in ["a1", "a2"]:
    for s in "123":
        e(a, "u0" + s)
for s in "123":
    e("u0" + s, "u1" + s)
    e("m1", "u1" + s)
    e("u1" + s, "u2" + s)
e("u21", "u22"); e("u21", "v1"); e("u22", "v1")
e("u23", "v2"); e("u23", "v3"); e("v2", "v3")
for b in ["b1", "b2"]:
    for s in "123":
        e(b, "z" + s)
for s in "123":
    e("v" + s, "z" + s)

n = 20
N = [0] * n
for f in E:
    a, b = tuple(f)
    N[a] |= 1 << b
    N[b] |= 1 << a
assert len(E) == 30 and all(bin(x).count("1") == 3 for x in N), "not cubic"

lean = Path(__file__).resolve().parent.parent / "Lab/OneTwoDomination/Basic.lean"
m = re.search(r"def edges : List \(ℕ × ℕ\) := \[(.*?)\]", lean.read_text())
lean_edges = {frozenset(map(int, p)) for p in re.findall(r"\((\d+), (\d+)\)", m.group(1))}
assert lean_edges == E, "Lean edge list differs from the paper's H(1)"

pc = [bin(i).count("1") for i in range(1 << 10)]


def pop(x):
    return pc[x & 1023] + pc[x >> 10]


gamma, cind = n, 0
for S in range(1 << n):
    k = pop(S)
    if k < gamma:
        ok = True
        for v in range(n):
            if (S >> v) & 1:
                if pop(N[v] & S) < 2:
                    ok = False; break
            elif not (N[v] & S):
                ok = False; break
        if ok:
            gamma = k
    if k > cind and all(pop(N[v] & S) == 2 for v in range(n) if (S >> v) & 1):
        cind = k

print("gamma_12 =", gamma, " c_ind =", cind)
assert gamma == 13 and cind == 12 and 2 * cind >= n + 4 and gamma > cind
print("OK: H(1) is a counterexample to the Erves-Tepeh conjecture")
sys.exit(0)
