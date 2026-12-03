from math import comb
def minsum(S, n):
    if S <= 0: return 0
    a, b = divmod(S, n); return (n - b) * comb(a, 2) + b * comb(a + 1, 2)
for q in (3, 4, 5):
    N = q * q + q; Z = q ** 3 + 2 * q * q
    for t in range(1, 7):
        T = Z - t
        bad = [d for d in range(q + 2, N + 1) if minsum(T - (N - 1) - d, N - 1) <= comb(N - d, 2)]
        amin = T - q * N   # number of full (degree q+1) columns needed if all degrees <= q+1
        print(f"q={q} ones=Z-{t}={T}: degree<=q+1 forced: {not bad} (fails at d={bad[:3]}); full columns >= {amin}")
