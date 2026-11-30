"""Cross-check for ME-1 (Melnikov's valency-variety problem), independent of the Lean code.

Builds Ferudun's 37-vertex graph F_3^(3) + K_1 (zenodo 10.5281/zenodo.23261539, Remark 3.3) by name,
then checks: degrees are 0..29 with 13 repeated eight times (w = 30), the bound
ceil(floor(w/2)/(n-w)) equals 3, the graph contains a triangle (so chi >= 3) and has a proper
3-colouring (so chi = 3). Melnikov's conjecture asks for chi > 3, so it fails.
Also checks that the Lean labelling (Lab/Melnikov/Main.lean, `lower`) gives the same edge set.
"""
from collections import Counter
from fractions import Fraction
from math import ceil

A = [f"x{i}" for i in range(1, 7)]
B = [f"x'{i}" for i in range(1, 8)]
C = [f"g{i}" for i in range(1, 4)]
Y = {"y0": C, "y1": A[:1], "y2": A[:2], "y3": A[:3] + C[:2], "y4": A[:4], "y5": A[:5] + C[:1]}
Z = {f"z{t}": A + B[:t] for t in range(1, 7)}
P = {f"p{i}": A + B for i in range(1, 9)}
V = A + B + C + list(Y) + list(Z) + list(P) + ["iso"]
E = {frozenset((u, v)) for X, W in ((A, B), (A, C), (B, C)) for u in X for v in W}
for d in (Y, Z, P):
    E |= {frozenset((u, v)) for u, N in d.items() for v in N}

n = len(V)
deg = {v: sum(v in e for e in E) for v in V}
cnt = Counter(deg.values())
assert n == 37
assert sorted(cnt) == list(range(30)) and cnt[13] == 8 and all(cnt[d] == 1 for d in cnt if d != 13)
w = len(cnt)
bound = ceil(Fraction(w // 2, n - w))
assert (w, bound) == (30, 3)

col = {v: 0 for v in A + ["iso"]}
col.update({v: 1 for v in B + list(Y)})
col.update({v: 2 for v in C + list(Z) + list(P)})
assert all(col[u] != col[v] for u, v in map(tuple, E))
assert frozenset((A[0], B[0])) in E and frozenset((A[0], C[0])) in E and frozenset((B[0], C[0])) in E

# Lean labelling: index = position in V.
def lower(i):
    if 6 <= i <= 12: return list(range(6))
    if 13 <= i <= 15: return list(range(13))
    table = {16: [13, 14, 15], 17: [0], 18: [0, 1], 19: [0, 1, 2, 13, 14], 20: [0, 1, 2, 3], 21: [0, 1, 2, 3, 4, 13]}
    if i in table: return table[i]
    if 22 <= i <= 27: return list(range(6 + (i - 21)))
    if 28 <= i <= 35: return list(range(13))
    return []
EL = {frozenset((V[i], V[j])) for i in range(n) for j in lower(i)}
assert EL == E

print(f"n = {n}, w = {w}, bound = {bound}, chi = 3: Melnikov's conjecture (chi > bound) fails")
