"""Fast double-precision exploration of high-order weak foci for a sign pattern.
Stage k solves Hopf + L1..L(k-1) = 0 (least squares from the stage k-1 point).
Candidates are later refined in high precision (refine.py) before being trusted."""
import sys, json, math, random, time, argparse
import numpy as np
from scipy.optimize import least_squares
from focus import focus_quantities, char_coeffs, ComplexRing
from patterns import PATTERNS

def free_entries(s):
    """Entries carrying a parameter: nonzero ones except A11 (fixed to 1 = time scale)."""
    return [(i, j) for i in range(3) for j in range(3) if s[i][j] != 0 and (i, j) != (0, 0)]

def build(theta, s):
    A = [[float(s[i][j]) for j in range(3)] for i in range(3)]
    for t, (i, j) in enumerate(free_entries(s)):
        A[i][j] = s[i][j] * math.exp(theta[t])
    return A

def evalL(theta, s, m):
    A = build(theta, s)
    T, S, D = char_coeffs(A)
    if S <= 0:
        return None
    hopf = (D - S*T) / S**1.5
    return hopf, (focus_quantities(A, m, ComplexRing) if m else [])

def resid_stage(theta, s, k, tau, v, pin):
    """Hopf, L1..L(k-2)=0, L(k-1)=tau*v, L(k)=pin (pin optional)."""
    m = k if pin is not None else k - 1
    r = evalL(theta, s, m)
    n = k + (pin is not None)
    if r is None:
        return np.full(n, 1e3)
    hopf, L = r
    out = [hopf] + list(L[:k-2])
    if k >= 2:
        out.append((L[k-2] - tau*v) / abs(v))
    if pin is not None:
        out.append((L[k-1] - pin) / abs(pin))
    return np.array(out)

OFFD = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)]

def init_hopf(s, rng):
    fe = free_entries(s)
    offd = [e for e in fe if e[0] != e[1]]
    for _ in range(5000):
        theta = [rng.gauss(0, 0.8) for _ in range(len(fe))]
        i, j = rng.choice(offd)
        def f(x):
            A = build(theta, s); A[i][j] = x
            T, S, D = char_coeffs(A); return D - S*T, S
        f0, _ = f(0.0); f1, _ = f(1.0)
        if f1 == f0:
            continue
        x = -f0 / (f1 - f0)
        if x * s[i][j] <= 0 or abs(math.log(abs(x))) > 5:
            continue
        theta[fe.index((i, j))] = math.log(abs(x))
        if f(x)[1] <= 0:
            continue
        return np.array(theta)
    return None

def solve(theta, args):
    sol = least_squares(resid_stage, theta, args=args, method='trf' if len(theta) >= len(resid_stage(theta, *args)) else 'trf', xtol=1e-15, ftol=1e-15,
                        gtol=1e-15, max_nfev=600, bounds=(-6, 6), jac='3-point', x_scale='jac')
    r = resid_stage(sol.x, *args)
    return sol.x, float(np.max(np.abs(r)))

def stage(theta, s, k, steps, pin_mode):
    L = evalL(theta, s, k)[1]
    v = L[k-2]
    pin = L[k-1] if (pin_mode and k + 1 <= len(theta)) else None
    for j in range(1, steps + 1):
        tau = (steps - j) / steps
        th, res = solve(theta, (s, k, tau, v, pin))
        if res > 1e-10:
            return None
        theta = th
    return theta

def climb(s, rng, kmax=8, steps=6, verbose=False):
    theta = init_hopf(s, rng)
    if theta is None:
        return []
    out = []
    for k in range(2, kmax + 1):
        th = None
        for pin_mode in (False, True):
            cand = stage(theta, s, k, steps, pin_mode)
            if cand is None:
                continue
            Lall = evalL(cand, s, k)[1]
            if abs(Lall[k-1]) > 1e-6 * max(1.0, max(abs(x) for x in evalL(theta, s, k)[1])):
                th = cand; break
        if th is None:
            break
        theta = th
        Lall = evalL(theta, s, k)[1]
        out.append({'order': k, 'theta': [float(x) for x in theta], 'Lk': float(Lall[k-1]),
                    'lower': [float(x) for x in Lall[:k-1]]})
        if verbose:
            print('   order', k, 'L_k = %.4g' % Lall[k-1], flush=True)
    return out

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('pattern')
    ap.add_argument('--starts', type=int, default=10)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--kmax', type=int, default=8)
    ap.add_argument('--log', default=None)
    a = ap.parse_args()
    s = PATTERNS[a.pattern]['A'] if a.pattern in PATTERNS else json.loads(a.pattern)
    rng = random.Random(a.seed)
    best = 0
    for st in range(a.starts):
        t = time.time()
        res = climb(s, rng, a.kmax, verbose=False)
        top = res[-1] if res else None
        rec = {'pattern': a.pattern, 'seed': a.seed, 'start': st, 'order': top['order'] if top else 0,
               'top': top, 'sec': round(time.time() - t, 1)}
        best = max(best, rec['order'])
        print(json.dumps(rec) if rec['order'] >= 6 else json.dumps({k: rec[k] for k in ('start', 'order', 'sec')}), flush=True)
        if a.log:
            with open(a.log, 'a') as fh:
                fh.write(json.dumps(rec) + '\n')
    print('BEST ORDER', best)
