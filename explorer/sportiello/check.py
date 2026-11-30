"""Brute-force cross-check for SP-1 (Sportiello's conjecture B >= A), independent of the Lean code.

Band lambda = {(x, y) in [7]^2 : -3 <= y - x <= 4}, x = column, y = row from the top (0-based here).
A: permutations in lambda with no i1<i2<i3, s(i1)<s(i2)<s(i3), (i3, s(i1)) and (i1, s(i3)) in lambda.
B: pairs (s, c), c: positions -> {red, blue}, with no red pair i1<i2, s(i1)<s(i2), (i1, s(i2)) in lambda,
   and no blue pair i1<i2, s(i1)<s(i2), (i2, s(i1)) in lambda.
Also checks the full square (Catalan / central binomial) for n <= 5 and the transpose band.
Expected: |S| = 1066, A = 536, B = 515 (Ferudun, zenodo 10.5281/zenodo.23006715, Theorem 2.1).
"""
from itertools import combinations, permutations
from math import comb


def counts(n, lam):
    S = [s for s in permutations(range(n)) if all(lam(i, s[i]) for i in range(n))]
    A = sum(
        not any(s[a] < s[b] < s[c] and lam(c, s[a]) and lam(a, s[c]) for a, b, c in combinations(range(n), 3))
        for s in S)
    B = 0
    for s in S:
        inc = [(a, b) for a, b in combinations(range(n), 2) if s[a] < s[b]]
        for mask in range(1 << n):
            red = [(mask >> i) & 1 == 1 for i in range(n)]
            if not any((red[a] and red[b] and lam(a, s[b])) or (not red[a] and not red[b] and lam(b, s[a]))
                       for a, b in inc):
                B += 1
    return len(S), A, B


for n in range(1, 6):
    assert counts(n, lambda x, y: True)[1:] == ((comb(2 * n, n) // (n + 1)), comb(2 * n, n)), n
band = counts(7, lambda x, y: -3 <= y - x <= 4)
transpose = counts(7, lambda x, y: -4 <= y - x <= 3)
print("band: |S| = %d, A = %d, B = %d" % band)
print("transpose: |S| = %d, A = %d, B = %d" % transpose)
assert band == transpose == (1066, 536, 515)
print("OK: A > B, Sportiello's conjecture fails")
