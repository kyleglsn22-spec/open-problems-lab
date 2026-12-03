"""Move two fixed parameters to chosen rationals while staying on L1..L_{k-1}=0 (continuation)."""
import sys, pickle
import mpmath as mp
from climb import Ls
mp.mp.dps = 80


def solve(p, unk, k, iters=30):
    for _ in range(iters):
        f0 = Ls(p, k - 1)
        J = mp.matrix(k - 1, len(unk)); h = mp.mpf('1e-40')
        for c, j in enumerate(unk):
            q = list(p); q[j] += h
            f1 = Ls(q, k - 1)
            for i in range(k - 1):
                J[i, c] = (f1[i] - f0[i]) / h
        dx = mp.lu_solve(J, mp.matrix(f0))
        for c, j in enumerate(unk):
            p[j] -= dx[c]
        if mp.norm(dx) < mp.mpf('1e-60'):
            return p, True
    return p, False


src, k, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
targets = {}
for item in sys.argv[4].split(','):
    i, q = item.split('='); a, b = q.split('/'); targets[int(i)] = mp.mpf(int(a)) / int(b)
p = [mp.mpf(s) for s in pickle.load(open(src, 'rb'))]
unk = [j for j in range(8) if j not in targets]
start = {i: p[i] for i in targets}
steps = 20
for s in range(1, steps + 1):
    for i in targets:
        p[i] = start[i] + (targets[i] - start[i]) * s / steps
    p, ok = solve(p, unk, k)
    if not ok:
        print("failed at step", s); sys.exit(1)
L = Ls(p, k + 1)
print("L:", [mp.nstr(x, 5) for x in L])
pickle.dump([mp.nstr(x, 75) for x in p], open(out, 'wb'))
