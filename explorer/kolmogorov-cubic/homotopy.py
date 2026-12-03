"""From an order-(k) point (L1..L_{k-1}=0, L_k=c!=0), track L1..L_{k-1}=0, L_k=(1-t)c to t=1
(continuation stays on the same component, unlike plain Newton which may fall onto the centre set).
Then repeat for k+1."""
import sys, random, time
import mpmath as mp
from climb import Ls, jac, newton
mp.mp.dps = 60


def corrector(p, k, target, iters=12):
    for _ in range(iters):
        f0, J = jac(p, k)
        f0 = list(f0); f0[-1] -= target
        sc = [1 / max(mp.mpf(1), max(abs(J[i, j]) for j in range(8))) for i in range(k)]
        Js = mp.matrix(k, 8); fs = mp.matrix(k, 1)
        for i in range(k):
            fs[i] = f0[i] * sc[i]
            for j in range(8):
                Js[i, j] = J[i, j] * sc[i]
        if mp.norm(fs) < mp.mpf('1e-45'):
            return p, True
        y = mp.lu_solve(Js * Js.T, fs)
        st = Js.T * y
        p = [p[j] - st[j] for j in range(8)]
    return p, mp.norm(fs) < mp.mpf('1e-30')


def track(p, k):
    c = Ls(p, k)[-1]
    t, dt = mp.mpf(0), mp.mpf('0.05')
    while t < 1:
        tn = min(mp.mpf(1), t + dt)
        q, ok = corrector(p, k, (1 - tn) * c)
        if ok and max(abs(x) for x in q) < 50 and max(abs(q[j]-p[j]) for j in range(8)) < 0.5:
            p, t = q, tn
            dt = min(dt * 1.5, mp.mpf('0.2'))
        else:
            dt /= 2
            if dt < mp.mpf('1e-6'):
                return p, False
    return p, True


def climb(p, k0, kmax=8, tag=""):
    """p has L1..L_{k0-1}=0. Drive L_{k0}, L_{k0+1}, ... to zero."""
    k = k0
    while k <= kmax:
        L = Ls(p, k + 1)
        if abs(L[k - 1]) < mp.mpf('1e-35'):
            print(tag, f"L{k} already ~0: likely centre", flush=True); return p, k
        p2, ok = track(p, k)
        if not ok:
            print(tag, f"track failed at k={k}", flush=True); return p, k
        L = Ls(p2, k + 2)
        print(tag, f"reached L1..L{k}=0; L{k+1}={mp.nstr(L[k],8)} L{k+2}={mp.nstr(L[k+1],8)} p={[mp.nstr(x,8) for x in p2]}", flush=True)
        if abs(L[k]) < mp.mpf('1e-30'):
            print(tag, "fell on centre set", flush=True); return p, k
        p = p2; k += 1
    return p, k


if __name__ == "__main__":
    s0, s1 = int(sys.argv[1]), int(sys.argv[2])
    for s in range(s0, s1):
        random.seed(s)
        p = [mp.mpf(random.uniform(-3, 3)) for _ in range(8)]
        p, ok = newton(p, 1)
        if not ok: continue
        t = time.time()
        p, k = climb(p, 2, tag=f"seed {s}")
        print(f"RESULT seed {s} order {k} time {time.time()-t:.0f}s p={[mp.nstr(x,30) for x in p]}", flush=True)
