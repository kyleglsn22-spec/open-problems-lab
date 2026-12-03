"""Lemma 2 of README.md for general q: a C4-free (q^2+q)-square 0/1 matrix with >= q^3+2q^2-1 ones has no
row of degree d >= q+2. Prints, for each d, the convexity lower bound vs the column-pair upper bound."""
import sys
from math import comb
def minsum(S, n):
    if S <= 0: return 0
    a, b = divmod(S, n); return (n - b) * comb(a, 2) + b * comb(a + 1, 2)
for q in range(2, int(sys.argv[1]) + 1 if len(sys.argv) > 1 else 14):
    N = q * q + q; T = q ** 3 + 2 * q * q - 1
    bad = [d for d in range(q + 2, N + 1) if minsum(T - (N - 1) - d, N - 1) <= comb(N - d, 2)]
    print(f"q={q}: " + ("Lemma 2 holds for every d" if not bad else f"bound fails for d={bad}"))
    if q == 4:
        for d in range(5, N + 1):
            need = T - (N - 1) - d
            print(f"   d={d}: ones>={need}, min sum C(r,2)={minsum(need, N - 1)}, C({N-d},2)={comb(N - d, 2)}")
