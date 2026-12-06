"""Numerical check of the key inequality in QS-1 (ledger/erdos-840.md):
for g = sum_{a in A} 1_[a, a+h), max (g*g) <= 2h^2 + 2hE, where E = C(k+1,2) - |A+A|.
The continuous convolution of these step functions is piecewise linear with knots at integers,
so its maximum is the maximum of the discrete convolution of the unit-step samples.
Usage: python3 check_finite.py"""
import numpy as np, random

def greedy_sidon(m):
    S, sums, x = [1], {2}, 1
    while len(S) < m:
        x += 1
        new = {x + s for s in S} | {2 * x}
        if not new & sums:
            S.append(x); sums |= new
    return S

def check(A, hs):
    A = sorted(A); N = max(A); k = len(A)
    E = k * (k + 1) // 2 - len({a + b for a in A for b in A})
    for h in hs:
        g = np.zeros(N + h + 2, dtype=np.int64)
        for a in A: g[a:a + h] += 1
        m = int(np.convolve(g, g).max())
        assert m <= 2 * h * h + 2 * h * E, (h, m, E)
        print(f"k={k} N={N} E={E} h={h}: max g*g = {m} <= {2*h*h + 2*h*E}")

B = greedy_sidon(25); N = 3 * max(B) + 3
check(set(B) | {N + 1 - b for b in B}, [1, 3, 10, 40])       # Erdos-Freud shape
random.seed(1)
for _ in range(5):
    check(random.sample(range(1, 400), 30), [1, 2, 7, 25])     # arbitrary sets
print("all checks passed")
