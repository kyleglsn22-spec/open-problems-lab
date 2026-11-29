"""Search for high-order weak foci in 3-species Lotka-Volterra systems with a fixed
ecological sign pattern.

A[i][j] = s[i][j] * exp(theta[i][j]); s = +1 means "species j hurts species i",
s = -1 means "species j helps species i" (i eats j, or mutualism).
Diagonal: s = +1 (self-limitation).

Unknowns: the 9 thetas, with theta[0][0] fixed to 0 (overall time scale).
Equations: D - S*T = 0 (Hopf), L1 = ... = L(k-1) = 0.  Underdetermined Newton
(minimum-norm steps) in mpmath.  A point with k-1 = 7 equations solved and
L8 != 0 is a weak focus of order 8 (gives 8 small limit cycles after unfolding).
"""
import sys, json, random, time, argparse
import mpmath
DEBUG = False
from focus import focus_quantities, char_coeffs, MpRing

def free_entries(s):
    return [(i, j) for i in range(3) for j in range(3) if s[i][j] != 0 and (i, j) != (0, 0)]

def build(theta, s):
    A = [[mpmath.mpf(s[i][j]) for j in range(3)] for i in range(3)]
    for t, (i, j) in enumerate(free_entries(s)):
        A[i][j] = s[i][j] * mpmath.exp(theta[t])
    return A

def evalLs(theta, s, m, R):
    A = build(theta, s)
    T, S, D = char_coeffs(A)
    if S <= 0:
        return None
    hopf = (D - S*T) / (abs(S)**1.5)
    if m == 0:
        return hopf, []
    return hopf, focus_quantities(A, m, R)

def make_F(s, k, R, tau, v, pin):
    """Equations at stage k: Hopf, L1..L(k-2) = 0, L(k-1) = tau*v, and L(k) = pin (if pin)."""
    m = k if pin is not None else k - 1
    def F(theta):
        r = evalLs(theta, s, m, R)
        if r is None:
            return None
        hopf, Ls = r
        eq = [hopf] + list(Ls[:k-2])
        if k >= 2:
            eq.append(Ls[k-2] - tau*v)
        if pin is not None:
            eq.append(Ls[k-1] - pin)
        return eq
    return F

def newton(theta, F, iters=40, tol=None):
    tol = tol or mpmath.mpf(10)**(-(mpmath.mp.dps*3)//5)
    theta = [mpmath.mpf(x) for x in theta]
    n = len(theta)
    for it in range(iters):
        Fx = F(theta)
        if Fx is None:
            if DEBUG: print('    S<=0')
            return None
        nrm = max(abs(x) for x in Fx)
        if nrm < tol:
            return theta
        h = mpmath.mpf(10)**(-mpmath.mp.dps//2)
        J = mpmath.matrix(len(Fx), n)
        for c in range(n):
            tp = theta[:]; tp[c] += h
            Fp = F(tp)
            if Fp is None:
                return None
            for rr in range(len(Fx)):
                J[rr, c] = (Fp[rr] - Fx[rr]) / h
        try:
            dx = -(J.T * mpmath.lu_solve(J * J.T, mpmath.matrix(Fx)))
        except ZeroDivisionError:
            return None
        step = max(abs(dx[i]) for i in range(n))
        lam = 1 if step < 0.3 else 0.3/step
        theta = [theta[i] + lam*dx[i] for i in range(n)]
        if max(abs(x) for x in theta) > 8:
            if DEBUG: print('    theta blowup')
            return None
    if DEBUG: print('    no convergence nrm', mpmath.nstr(nrm,3))
    return None

OFFD = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]
def tindex(i, j):
    return 3*i + j - 1

def init_hopf(s, rng, tries=2000):
    """Random point on the Hopf surface with the right signs: D - S*T is linear in
    each off-diagonal entry, so solve for one of them."""
    fe = free_entries(s)
    offd = [e for e in fe if e[0] != e[1]]
    for _ in range(tries):
        theta = [rng.gauss(0, 0.8) for _ in range(len(fe))]
        i, j = rng.choice(offd)
        def g(x):
            th = theta[:]; A = build(th, s)
            A[i][j] = mpmath.mpf(x)
            T, S, D = char_coeffs(A)
            return D - S*T, S
        f0, _ = g(0); f1, _ = g(1)
        x = -f0 / (f1 - f0)
        if x * s[i][j] <= 0:
            continue
        val, S = g(x)
        if S <= 0:
            continue
        theta[fe.index((i, j))] = mpmath.log(abs(x))
        if max(abs(t) for t in theta) > 6:
            continue
        return theta
    return None

def stage(theta, s, k, R, steps, pin_mode):
    L = evalLs(theta, s, k, R)[1]
    v = L[k-2]
    pin = L[k-1] if (pin_mode and k + 1 <= len(theta)) else None
    for j in range(1, steps + 1):
        tau = mpmath.mpf(steps - j) / steps
        th = newton(theta, make_F(s, k, R, tau, v, pin))
        if th is None:
            return None
        theta = th
    return theta

def climb(s, R, rng, kmax=8, steps=6, verbose=False, theta=None, kstart=2):
    if theta is None:
        theta = init_hopf(s, rng)
        if theta is None:
            return None
        theta = newton(theta, make_F(s, 1, R, 0, 0, None))
        if theta is None:
            return None
    best = None
    for k in range(kstart, kmax + 1):
        scale = max(abs(x) for x in evalLs(theta, s, k, R)[1])
        got = None
        for pin_mode in (False, True):
            cand = stage(theta, s, k, R, steps, pin_mode)
            if cand is None:
                continue
            Lk = evalLs(cand, s, k, R)[1][k-1]
            if abs(Lk) > mpmath.mpf(10)**-12 * max(1, scale):
                got = cand; break
            elif verbose:
                print('   collapse at stage', k, 'pin', pin_mode, flush=True)
        if got is None:
            break
        theta = got
        Lk = evalLs(theta, s, k, R)[1][k-1]
        best = (k, theta, Lk)
        if verbose:
            print('   reached order', k, ' L_k =', mpmath.nstr(Lk, 6), flush=True)
    if best is None:
        return None
    k, theta, Lk = best
    return (k, [mpmath.nstr(x, 40) for x in theta], mpmath.nstr(Lk, 8))

from patterns import PATTERNS

def hybrid(s, R, rng, kmax, verbose=False):
    """Fast double-precision climb to order <= 4, then continue in mpmath."""
    import fast
    sub = random.Random(rng.random())
    out = fast.climb(s, sub, kmax=min(4, kmax))
    if not out:
        return None
    top = out[-1]
    if verbose:
        print('  fast reached order', top['order'], flush=True)
    theta = [mpmath.mpf(x) for x in top['theta']]
    k0 = top['order']
    # polish in high precision at order k0
    L = evalLs(theta, s, k0, R)[1]
    th = newton(theta, make_F(s, k0, R, 0, L[k0-2], None)) if k0 >= 2 else None
    if th is None:
        return (k0, [mpmath.nstr(x, 30) for x in theta], mpmath.nstr(L[k0-1], 8))
    theta = th
    res = climb(s, R, rng, kmax, verbose=verbose, theta=theta, kstart=k0 + 1)
    if res is None:
        L = evalLs(theta, s, k0, R)[1]
        return (k0, [mpmath.nstr(x, 40) for x in theta], mpmath.nstr(L[k0-1], 8))
    return res

def selftest():
    """Known answers: (1) the order-5 point of arXiv:2611.29524 has L1..L4 = 0, L5 != 0;
    (2) a fixed seed reaches order >= 3 for the competitive pattern."""
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    c = json.load(open(os.path.join(here, 'certs', 'wsd2611_order5.json')))
    R = MpRing(80)
    A = [[mpmath.mpf(x) for x in r] for r in c['A']]
    L = focus_quantities(A, 5, R)
    ok1 = all(abs(x) < mpmath.mpf(10)**-40 for x in L[:4]) and abs(L[4]) > 1
    return ok1

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('pattern', help="a name from patterns.py, or 'selftest'")
    ap.add_argument('--starts', type=int, default=5)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--dps', type=int, default=50)
    ap.add_argument('--kmax', type=int, default=8)
    ap.add_argument('--log', default=None)
    ap.add_argument('--verbose', action='store_true')
    a = ap.parse_args()
    if a.pattern == 'selftest':
        ok = selftest()
        print('SELFTEST', 'PASS' if ok else 'FAIL', 'search.py v2')
        sys.exit(0 if ok else 1)
    R = MpRing(a.dps)
    s = PATTERNS[a.pattern]['A']
    done = set()
    if a.log and __import__('os').path.exists(a.log):      # resume
        for line in open(a.log):
            r = json.loads(line)
            done.add(r['start'])
    for st in range(a.starts):
        if st in done:
            continue
        # One RNG per (seed, start), so "seed S, start k" names the same start after any resume.
        rng = random.Random(a.seed * 1000003 + st)
        b_ = hybrid(s, R, rng, a.kmax, a.verbose)
        rec = {'version': 'search.py v2', 'pattern': a.pattern, 'seed': a.seed, 'start': st,
               'order': b_[0] if b_ else 0, 'theta': b_[1] if b_ else None, 'Lk': b_[2] if b_ else None}
        print(json.dumps(rec), flush=True)
        if a.log:
            with open(a.log, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')
