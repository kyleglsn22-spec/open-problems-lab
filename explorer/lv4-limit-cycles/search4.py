"""Search for high-order weak foci in 4-species Lotka-Volterra webs built around a
3-species module.

Start: a certified 3-species weak focus of order k0 (a cert file from explorer/lv3-limit-cycles/certs)
plus a 4th species with self-limitation A44 and weak links of prescribed signs to the module.
With weak links the order-k0 point persists (transversality), and the new entries are extra
parameters. Stage k drives L(k-1) to 0 by continuation (pinning L_k, as in the 3-species search,
to avoid sliding onto centre families), keeping D(Hopf) = 0 and L1..L(k-2) = 0.

A[i][j] = s[i][j] * exp(theta), A11 fixed (time scale). Arithmetic: python-flint acb midpoints
at --prec bits (fast); finite-difference Jacobian; minimum-norm Newton steps.

Species-4 links:  --row "r1,r2,r3"  signs of A[4][j] (effect of species j on species 4)
                  --col "c1,c2,c3"  signs of A[j][4] (effect of species 4 on species j)
e.g. a top predator 4 that eats species 1 only:  --row=-,0,0 --col=+,0,0
"""
import sys, os, json, math, random, argparse
import flint
from flint import acb, arb, arb_mat
from focusn import focus_quantities, AcbRing, hopf4

def parse_signs(t):
    return [{'+': 1, '-': -1, '0': 0}[x.strip()] for x in t.split(',')]

def free_entries(s):
    n = len(s)
    return [(i, j) for i in range(n) for j in range(n) if s[i][j] != 0 and (i, j) != (0, 0)]

class Problem:
    def __init__(self, s, prec):
        self.s = s
        self.fe = free_entries(s)
        self.R = AcbRing(prec)
        self.prec = prec

    def build(self, theta):
        s = self.s
        A = [[acb(s[i][j]) for j in range(4)] for i in range(4)]
        for t, (i, j) in enumerate(self.fe):
            A[i][j] = s[i][j] * acb(theta[t]).exp()
        return A

    def evalL(self, theta, m):
        A = self.build(theta)
        H, w2, (c1, c2, c3, c4) = hopf4(A)
        if not float(w2.real.mid()) > 0:
            return None
        hopf = H / abs(c1 * c2 * c3).real
        if m == 0:
            return hopf, []
        return hopf, focus_quantities(A, m, self.R, omega2=w2)

def mid(x):
    return arb(acb(x).real.mid())

def F_stage(P, k, tau, v, pin):
    m = k if pin is not None else k - 1
    def F(theta):
        r = P.evalL(theta, m)
        if r is None:
            return None
        hopf, L = r
        eq = [mid(hopf)] + [mid(x) for x in L[:k - 2]]
        if k >= 2:
            eq.append(mid(L[k - 2]) - tau * v)
        if pin is not None:
            eq.append(mid(L[k - 1]) - pin)
        return eq
    return F

def newton(P, theta, F, iters=30):
    tol = arb(2) ** (-(P.prec * 3) // 5)
    n = len(theta)
    h = arb(2) ** (-P.prec // 2)
    prev = None
    for it in range(iters):
        Fx = F(theta)
        if Fx is None:
            return None
        nrm = max(abs(x) for x in Fx)
        if os.environ.get('DEBUG') == '2': print('   newton it', it, 'resid', nrm.str(3, radius=False), flush=True)
        if nrm < tol:
            return theta
        if it > 3 and nrm > prev * 0.9:
            return None
        prev = nrm
        J = []
        for c in range(n):
            tp = list(theta); tp[c] = tp[c] + h
            Fp = F(tp)
            if Fp is None:
                return None
            J.append([(Fp[r] - Fx[r]) / h for r in range(len(Fx))])
        Jm = arb_mat([[J[c][r].mid() for c in range(n)] for r in range(len(Fx))])
        try:
            y = (Jm * Jm.transpose()).solve(arb_mat([[x.mid()] for x in Fx]), nonstop=True)
        except Exception:
            return None
        dx = Jm.transpose() * y
        dx = [arb(dx[i, 0].mid()) for i in range(n)]
        if not all(d.is_finite() for d in dx):
            return None
        step = max(abs(float(d)) for d in dx)
        lam = 1 if step < 0.3 else 0.3 / step
        theta = [arb((theta[i] - lam * dx[i]).mid()) for i in range(n)]
        if max(abs(float(x)) for x in theta) > 9:
            return None
    return None

def stage(P, theta, k, steps, pin_mode, min_step=1/2000):
    """Adaptive continuation tau: 1 -> 0 of L(k-1) = tau * v (step halves on failure)."""
    L = P.evalL(theta, k)[1]
    v = mid(L[k - 2])
    pin = mid(L[k - 1]) if pin_mode and k + 1 <= len(theta) else None
    tau, dt = 1.0, 1.0 / steps
    while tau > 0:
        t_new = max(0.0, tau - dt)
        th = newton(P, theta, F_stage(P, k, arb(t_new), v, pin), iters=12)
        if th is None:
            dt /= 2
            if dt < min_step:
                if os.environ.get('DEBUG'):
                    print('   stage', k, 'pin', pin_mode, 'stuck at tau', tau, flush=True)
                return None
            continue
        theta, tau = th, t_new
        dt = min(dt * 1.5, 0.5)
    return theta

def embed(cert, row, col, rng, eps_mag):
    A3 = cert['A']
    s3 = cert['pattern']
    s = [list(s3[i]) + [col[i]] for i in range(3)] + [row + [1]]
    fe = free_entries(s)
    theta = []
    # rescale so that A11 = 1 (the 3-species certs already satisfy this or not; normalise)
    a11 = abs(float(A3[0][0]))
    for (i, j) in fe:
        if i < 3 and j < 3:
            theta.append(arb(abs(arb(A3[i][j]) / arb(A3[0][0]))).log())
        elif i == 3 and j == 3:
            theta.append(arb(rng.gauss(0, 0.7)))
        else:
            theta.append(arb(math.log(eps_mag) + rng.gauss(0, 0.5)))
    return s, [arb(x.mid()) for x in theta]

def grow(P, theta, k0, idx, target, min_step=1/500):
    """Move along the order-k0 set (Hopf, L1..L(k0-1) = 0) while the parameters idx go
    linearly from their current values to target (adaptive steps)."""
    base = [theta[c] for c in idx]
    s_, ds = 0.0, 0.25
    while s_ < 1:
        s_new = min(1.0, s_ + ds)
        goal = [base[t] + (target[t] - base[t]) * arb(s_new) for t in range(len(idx))]
        F0 = F_stage(P, k0, arb(0), arb(0), None)
        def F(th):
            e = F0(th)
            if e is None:
                return None
            return e + [th[c] - goal[t] for t, c in enumerate(idx)]
        th = newton(P, theta, F, iters=12)
        if th is None:
            ds /= 2
            if ds < min_step:
                if os.environ.get('DEBUG'):
                    print('   grow stuck at', s_, flush=True)
                return theta, s_
            continue
        theta, s_ = th, s_new
        ds = min(ds * 1.5, 0.5)
    return theta, 1.0

def random_start(s, rng, tries=3000):
    """Random point on the Hopf set H = 0 with the right signs (H is quadratic in each entry)."""
    fe = free_entries(s)
    offd = [t for t, (i, j) in enumerate(fe) if i != j]
    P = Problem(s, flint.ctx.prec)
    for _ in range(tries):
        theta = [arb(rng.gauss(0, 0.8)) for _ in fe]
        t = rng.choice(offd); i, j = fe[t]
        vals = []
        for x in (0, 1, -1):
            A = P.build(theta); A[i][j] = acb(x)
            vals.append(hopf4(A)[0].real)
        f0, f1, fm = vals
        a2 = (f1 + fm) / 2 - f0; a1 = (f1 - fm) / 2
        roots = []
        if abs(float(a2)) < 1e-14:
            roots = [-f0 / a1]
        else:
            disc = a1 * a1 - 4 * a2 * f0
            if disc < 0:
                continue
            roots = [(-a1 + disc.sqrt()) / (2 * a2), (-a1 - disc.sqrt()) / (2 * a2)]
        for x in roots:
            if float(x) * s[i][j] <= 0:
                continue
            th = list(theta); th[t] = arb(abs(x).log().mid())
            if abs(float(th[t])) > 5:
                continue
            A = P.build(th)
            H, w2, cs = hopf4(A)
            if float(w2.real.mid()) > 0:
                return [arb(x.mid()) for x in th]
    return None

def climb(P, theta, k0, kmax, steps, log=None, grow_idx=None, grow_target=None):
    # restore Hopf + L1..L(k0-1) = 0 at the embedded point
    L = P.evalL(theta, k0)[1]
    th = newton(P, theta, F_stage(P, k0, arb(0), arb(0), None))
    if th is None:
        return None, k0 - 1
    theta = th
    if grow_idx:
        theta, reached = grow(P, theta, k0, grow_idx, grow_target)
        if os.environ.get('DEBUG'):
            print('   grow reached', reached, 'links', [round(float(theta[c].exp()), 4) for c in grow_idx], flush=True)
    best = (k0, theta, mid(P.evalL(theta, k0)[1][k0 - 1]))
    for k in range(k0 + 1, kmax + 1):
        scale = max(abs(mid(x)) for x in P.evalL(theta, k)[1])
        got = None
        for pin_mode in (True, False):
            cand = stage(P, theta, k, steps, pin_mode)
            if cand is None:
                continue
            Lk = mid(P.evalL(cand, k)[1][k - 1])
            if abs(Lk) > arb(10) ** -15 * max(1, scale):
                got = cand
                break
        if got is None:
            break
        theta = got
        best = (k, theta, mid(P.evalL(theta, k)[1][k - 1]))
        if log:
            log(k, theta, best[2])
    return best, best[0]

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'selftest':
        import selftest4
        ok = selftest4.main()
        print('SELFTEST', 'PASS' if ok else 'FAIL', 'search4.py v1.1')
        sys.exit(0 if ok else 1)
    import time
    T0 = time.time()
    ap = argparse.ArgumentParser()
    ap.add_argument('base', help='3-species certificate JSON (order k0 weak focus)')
    ap.add_argument('--row', required=True)
    ap.add_argument('--col', required=True)
    ap.add_argument('--seed', type=int, default=0)
    ap.add_argument('--starts', type=int, default=4)
    ap.add_argument('--eps', type=float, default=0.001)
    ap.add_argument('--prec', type=int, default=500)
    ap.add_argument('--kmax', type=int, default=12)
    ap.add_argument('--steps', type=int, default=6)
    ap.add_argument('--tag', default='')
    ap.add_argument('--time-limit', type=float, default=0, help='do not begin a new start after this many seconds')
    ap.add_argument('--grow', type=float, default=0.3, help='typical link strength to grow to (0 = no growth)')
    ap.add_argument('--log', default=None)
    a = ap.parse_args()
    if a.base.startswith('random:'):
        # random:<3x3 module pattern name from ../lv3-limit-cycles/patterns.py>  -> climb from order 1
        sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lv3-limit-cycles'))
        from patterns import PATTERNS
        cert = {'pattern': PATTERNS[a.base.split(':')[1]]['A'], 'A': None, 'order': 1}
    else:
        cert = json.load(open(a.base))
    k0 = cert['order']
    row, col = parse_signs(a.row), parse_signs(a.col)
    done = set()
    if a.log and os.path.exists(a.log):
        for line in open(a.log):
            r = json.loads(line)
            if r.get('final'):
                done.add(r['start'])
    for st in range(a.starts):
        if st in done:
            continue
        if a.time_limit and time.time() - T0 > a.time_limit:
            print(json.dumps({'version': 'search4.py v1.1', 'stopped': 'time_limit', 'next_start': st}), flush=True)
            break
        rng = random.Random(a.seed * 1000003 + st)
        flint.ctx.prec = a.prec
        if cert['A'] is None:
            s = [list(cert['pattern'][i]) + [col[i]] for i in range(3)] + [row + [1]]
            theta = random_start(s, rng)
            if theta is None:
                continue
        else:
            s, theta = embed(cert, row, col, rng, a.eps)
        P = Problem(s, a.prec)
        def logfn(k, th, Lk, final=False):
            A = P.build(th)
            rec = {'version': 'search4.py v1.1', 'tag': a.tag, 'base': os.path.basename(a.base),
                   'row': a.row, 'col': a.col, 'seed': a.seed, 'start': st, 'order': k,
                   'pattern': s, 'theta': [x.mid().str(60, radius=False) for x in th],
                   'Lk': Lk.str(10, radius=False), 'final': final}
            print(json.dumps(rec), flush=True)
            if a.log:
                with open(a.log, 'a') as fh:
                    fh.write(json.dumps(rec) + '\n')
        fe = free_entries(s)
        gidx = [t for t, (i, j) in enumerate(fe) if i == 3 or j == 3]
        gtarget = [arb(math.log(a.grow) + rng.gauss(0, 0.6)) if fe[c] != (3, 3) else arb(rng.gauss(0, 0.7))
                   for c in gidx] if a.grow else None
        best, k = climb(P, theta, k0, a.kmax, a.steps, log=lambda k, th, Lk: logfn(k, th, Lk),
                        grow_idx=gidx if (a.grow and cert['A'] is not None) else None, grow_target=gtarget)
        if best is None:
            rec = {'version': 'search4.py v1.1', 'tag': a.tag, 'seed': a.seed, 'start': st, 'order': 0, 'final': True}
            print(json.dumps(rec), flush=True)
            if a.log:
                open(a.log, 'a').write(json.dumps(rec) + '\n')
        else:
            logfn(best[0], best[1], best[2], final=True)
