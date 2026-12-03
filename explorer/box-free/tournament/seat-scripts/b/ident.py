# Check the slice identities on arbitrary 0/1 n x n matrices (n even), pure python.
# rows y, columns i.  h=n/2, q5=n/4 (codegree target; n=20 -> 5).
import random, sys
def check(M, n):
    h = n // 2; t = n / 4.0
    col = [[M[y][i] for y in range(n)] for i in range(n)]
    rho = [sum(c) - h for c in col]            # column imbalances
    rhop = [sum(r) - h for r in M]              # row imbalances
    Ey = sum(a * a for a in rho); Ez = sum(a * a for a in rhop); delta = sum(rho)
    def side(vecs):
        S1 = D = X = Q = 0
        for i in range(n):
            for j in range(i):
                d1 = sum(a & b for a, b in zip(vecs[i], vecs[j]))
                d0 = sum((1 - a) & (1 - b) for a, b in zip(vecs[i], vecs[j]))
                e1 = t - d1; e0 = t - d0
                S1 += e1 + e0; D += (e1 - e0) ** 2; X += e1 * (e1 - 1) + e0 * (e0 - 1); Q += (e1 + e0) ** 2
        return S1, D, X, Q
    S1c, Dc, Xc, Qc = side(col); S1r, Dr, Xr, Qr = side(M)
    npairs = n * (n - 1) // 2
    ok = [abs(S1c - (npairs * 2 * t - (n * (h * (h - 1))) - Ez)) < 1e-9,   # sum(e1+e0) = const - Ez
          abs(Dc - ((n - 2) * Ey + delta ** 2)) < 1e-9,
          abs(Dr - ((n - 2) * Ez + delta ** 2)) < 1e-9,
          abs(Qc - Qr) < 1e-9,
          abs((Ez - Ey) * (n - 4) / 2 - (Xr - Xc)) < 1e-9]
    return ok, (Ey, Ez, delta, S1c, Dc, Xc, Xr)
random.seed(1)
for n in (20, 12, 16):
    allok = True
    for trial in range(40):
        p = random.choice([0.5, 0.3, 0.5, 0.7])
        M = [[1 if random.random() < p else 0 for _ in range(n)] for _ in range(n)]
        ok, info = check(M, n); allok &= all(ok)
        if not all(ok): print(n, ok, info)
    print("n=%d identities hold on 40 random matrices: %s" % (n, allok))
# cube16 slices
L = [l.strip() for l in open((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../cube16.txt')) if l.strip()]
n = 16; c = [[[int(L[x][n * y + z]) for z in range(n)] for y in range(n)] for x in range(n)]
allok = True; tot = 0
for x in range(n):
    ok, info = check(c[x], n); allok &= all(ok); tot += info[0]
print("cube16 x-slices identities:", allok, "E_y(16-cube)=", tot)
