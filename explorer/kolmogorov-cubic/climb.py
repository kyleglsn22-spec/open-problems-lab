"""Climb the weak-focus order: solve L_1 = ... = L_k = 0 by least-norm Newton, then k+1.
Numerical (mpmath); certification is separate."""
import sys, random, time
import mpmath as mp
from focus2 import focus_quantities

mp.mp.dps = 60
I = mp.mpc(0, 1)
conj = lambda c: mp.conj(c)
re = lambda c: mp.re(c)


def Ls(p, N):
    return focus_quantities([mp.mpf(x) for x in p], N, I=I, conj=conj, re=re)


def jac(p, k, h=mp.mpf('1e-30')):
    f0 = Ls(p, k)
    J = mp.matrix(k, len(p))
    for j in range(len(p)):
        q = list(p); q[j] += h
        f1 = Ls(q, k)
        for i in range(k):
            J[i, j] = (f1[i] - f0[i]) / h
    return f0, J


def newton(p, k, iters=40, tol=mp.mpf('1e-40')):
    p = [mp.mpf(x) for x in p]
    for it in range(iters):
        f0, J = jac(p, k)
        # row-scale to tame growth of L_k
        sc = [1 / max(mp.mpf(1), max(abs(J[i, j]) for j in range(len(p)))) for i in range(k)]
        Js = mp.matrix(k, len(p)); fs = mp.matrix(k, 1)
        for i in range(k):
            fs[i] = f0[i] * sc[i]
            for j in range(len(p)):
                Js[i, j] = J[i, j] * sc[i]
        nr = mp.norm(fs)
        if nr < tol:
            return p, True
        JJt = Js * Js.T
        try:
            y = mp.lu_solve(JJt, fs)
        except ZeroDivisionError:
            return p, False
        step = Js.T * y
        # damped
        lam = mp.mpf(1)
        for _ in range(30):
            q = [p[j] - lam * step[j] for j in range(len(p))]
            if abs(q[1]) > mp.mpf('1e-6'):
                g = Ls(q, k)
                if mp.norm(mp.matrix([g[i] * sc[i] for i in range(k)])) < nr:
                    break
            lam /= 2
        else:
            return p, False
        p = q
        if max(abs(x) for x in p) > 1e4:
            return p, False
    return p, False


def run(seed, kmax=8):
    random.seed(seed)
    p = [random.uniform(-3, 3) for _ in range(8)]
    best = 0
    for k in range(1, kmax + 1):
        p2, ok = newton(p, k)
        if not ok:
            break
        p = p2
        best = k
        L = Ls(p, k + 1)
        print(f"seed {seed} k={k} L{k+1}={mp.nstr(L[k], 8)} p={[mp.nstr(x, 6) for x in p]}", flush=True)
    return best, p


if __name__ == "__main__":
    s0, s1 = int(sys.argv[1]), int(sys.argv[2])
    for s in range(s0, s1):
        t = time.time()
        b, p = run(s)
        print(f"RESULT seed {s} order {b+1} time {time.time()-t:.0f}s p={[mp.nstr(x, 30) for x in p]}", flush=True)
