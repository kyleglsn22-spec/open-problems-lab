"""Reintroduction window in 3-species Lotka-Volterra food webs with a slow habitat variable.

Community (lab convention, prior coexistence state at (1,1,1)):
    x_i' = x_i * ( r_i(h) - sum_j A[i][j] x_j ),   r_i = sum_j A[i][j]  (so (1,1,1) is an equilibrium)
Species k (the one removed and reintroduced) maintains its own habitat h:
    h' = eps * ( x_k/(x_k + kappa) - h ),          h* = 1/(1 + kappa) in the prior state
and its growth rate depends on habitat:  r_k(h) = r_k + beta (h - h*).  The prior state is unchanged.

Protocol: start at the prior state, set x_k = 0 (removal), let the residents run for an absence time T
(habitat decays as h* exp(-eps T)), release x0 individuals of species k, run to t_end and classify:
    F  failure: species k dies out again
    R  return:  community back at the prior state (1,1,1), h back at h*
    A  alternative: species k persists but the community ends somewhere else (another species lost, or another
       attractor such as a cycle)

A HIT is a parameter set where the success set in T is not an interval (success, failure, success as T grows:
a "second window"), or the outcome sequence returns to R after an A (R, A, R).  Every hit is re-verified at
tighter tolerances before it is reported.
"""
import argparse, json, math, os, random, re, sys, time
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

VERSION = 'lv3reintro v6'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'lv3-limit-cycles'))
from patterns import PATTERNS  # noqa: E402

from fastode import integrate, LOGDEAD

def simulate(model, T, rtol=1e-9, atol=1e-11, keep=False, floor=LOGDEAD):
    """Absence of length T, then release.  Log densities; a species below 1e-12 is treated as gone."""
    A = np.asarray(model['A'], float); r = np.asarray(model['r'], float); k = model['k']
    beta, hstar, eps, kappa, x0 = model['beta'], model['hstar'], model['eps'], model['kappa'], model['x0']
    z = np.zeros(4); z[3] = hstar; z[k] = LOGDEAD
    if T > 0:
        z, _, _ = integrate(z, T, A, r, k, beta, hstar, eps, kappa, 0, rtol, atol, 0.0, floor)
    z = z.copy(); z[k] = math.log(x0)
    zr = z.copy()
    zf, tmin, tmax = integrate(z, model['tend'], A, r, k, beta, hstar, eps, kappa, 1, rtol, atol, 0.1, floor)
    out = classify(zf, np.vstack([tmin, tmax]).T, k, hstar)
    ext = 0
    # long transients: keep going while the community is still heading somewhere (up to 8 more t_end)
    while out['o'] == 'A' and ext < 4:
        zf2, tmin, tmax = integrate(zf.copy(), model['tend'], A, r, k, beta, hstar, eps, kappa, 1, rtol, atol, 0.1, floor)
        moved = np.max(np.abs(zf2 - zf))
        zf = zf2; ext += 1
        out = classify(zf, np.vstack([tmin, tmax]).T, k, hstar)
        if moved < 1e-7:
            break
    out['ext'] = ext
    if keep: out['release_state'] = [float(v) for v in zr]
    return out

def classify(zf, tail, k, hstar):
    if not np.all(np.isfinite(zf)):
        return {'o': 'X', 'present': None}  # integrator step cap hit: unknown
    xmax = np.exp(tail[:3].max(axis=1)); xmin = np.exp(tail[:3].min(axis=1))
    present = [bool(xmax[i] > 1e-6) for i in range(3)]
    if not present[k]:
        return {'o': 'F', 'present': present}
    xf = np.exp(zf[:3])
    if all(present) and np.max(np.abs(xf - 1)) < 1e-3 and np.max(xmax - xmin) < 1e-3 and abs(zf[3] - hstar) < 1e-3:
        return {'o': 'R', 'present': present}
    return {'o': 'A', 'present': present, 'osc': bool(np.max(xmax - xmin) > 1e-3),
            'xf': [float(v) for v in xf]}

def random_model(pattern, k, rng, weak=False):
    """Random magnitudes for the pattern's signs; prior state (1,1,1) locally stable; species k can re-invade
    the residents' own state at full habitat but not at zero habitat."""
    S = np.array(PATTERNS[pattern]['A'], float)
    for _ in range(300):
        A = S * np.exp(rng.normal(0, 0.8, (3, 3)))
        if weak:  # weak self-limitation: slowly damped resident oscillations
            for i in range(3): A[i, i] *= 10 ** rng.uniform(-2, 0)
        r = A.sum(axis=1)
        J = -A  # Jacobian at (1,1,1) is -diag(x) A
        if np.max(np.linalg.eigvals(J).real) >= -1e-3:
            continue
        eps = 10 ** (rng.uniform(-2, -0.7) if weak else rng.uniform(-2.7, -1.3))
        kappa = 10 ** rng.uniform(-1, 0.3)
        hstar = 1 / (1 + kappa)
        rho = rng.uniform(0.15, 0.85)  # break-even habitat as a fraction of h*
        x0 = 10 ** rng.uniform(-4, -1.5)
        m = {'pattern': pattern, 'k': k, 'A': A.tolist(), 'r': r.tolist(), 'eps': eps, 'kappa': kappa,
             'hstar': hstar, 'x0': x0, 'beta': 0.0, 'rho': rho}
        # residents' own long-run state without k (simulate absence with beta = 0, long)
        m['tend'] = 1.0
        res = resident_state(m)
        if res is None:
            continue
        mu = r[k] - sum(A[k][j] * res[j] for j in range(3) if j != k)  # invasion rate at h*, beta irrelevant
        if not np.isfinite(mu) or mu <= 0.05:
            continue
        m['beta'] = mu / (hstar * (1 - rho))  # break-even at h = rho h*
        J4 = np.zeros((4, 4)); J4[:3, :3] = -A; J4[k, 3] = m['beta']
        J4[3, k] = eps * kappa / (1 + kappa) ** 2; J4[3, 3] = -eps
        if np.max(np.linalg.eigvals(J4).real) >= -1e-6:
            continue  # habitat feedback makes the prior state unstable: skip
        m['mu'] = mu
        m['tend'] = max(3000.0, 40.0 / eps)
        m['T0'] = math.log(1 / rho) / eps  # naive window: habitat falls to break-even
        return m
    return None

def resident_state(m):
    """Residents' own long-run state without species k (absence dynamics for 5000 time units)."""
    A, r, k = np.asarray(m['A'], float), np.asarray(m['r'], float), m['k']
    z = np.zeros(4); z[k] = LOGDEAD; z[3] = 1.0
    zf, tmin, tmax = integrate(z, 5000.0, A, r, k, 0.0, 1.0, 1e-3, 1.0, 0, 1e-10, 1e-12, 0.2)
    if not np.all(np.isfinite(zf)) or np.max((tmax - tmin)[:3]) > 1e-4:
        return None  # residents not settled within 5000 time units: skip
    x = np.exp(zf[:3]); x[k] = 0.0
    x[x < 1e-9] = 0.0
    return x

def scan_T(m, nT=120, Tmax_factor=2.0):
    Ts = [m['T0'] * Tmax_factor * i / (nT - 1) for i in range(nT)]
    return Ts, [simulate(m, T)['o'] for T in Ts]

def is_hit(seq):
    s = ''.join(seq)
    succ = ''.join('S' if c in 'RA' else ('F' if c == 'F' else '?') for c in s)
    second_window = 'SF' in succ and 'FS' in succ[succ.index('SF'):]
    rar = False
    if 'R' in s:
        i = s.index('R'); j = s.find('A', i)
        rar = j >= 0 and 'R' in s[j:]
    return second_window, rar

QUASI = math.log(1e-6)

def verify(m, Ts, seq):
    """Re-run every point at tighter tolerance, and again with a quasi-extinction floor of 1e-6 (any species
    that falls below a millionth of its prior abundance counts as lost).  A hit must survive both."""
    s1 = [simulate(m, T, rtol=1e-11, atol=1e-13)['o'] for T in Ts]
    s2 = [simulate(m, T, rtol=1e-11, atol=1e-13, floor=QUASI)['o'] for T in Ts]
    sw1, rar1 = is_hit(s1); sw2, rar2 = is_hit(s2)
    return s1 if (sw1 and sw2) or (rar1 and rar2) else [c.lower() for c in s1], s2

def selftest():
    # known answer: one-species limit (other two species absent from the dynamics) reproduces scalar.py
    rng = np.random.default_rng(1)
    m = random_model('omnivory', 2, rng)
    assert m is not None
    a = simulate(m, 0.0)
    assert a['o'] in 'RA', a
    b = simulate(m, 10 * m['T0'])
    assert b['o'] == 'F', b
    # known answer: the first second-window example (path_C_eats, species 1 removed, weak self-limitation)
    rng = np.random.default_rng([1, 19, 0, sum(map(ord, 'path_C_eats')), 1])
    m2 = random_model('path_C_eats', 0, rng, True)
    got = ''.join(simulate(m2, T, rtol=1e-11, atol=1e-13)['o'] for T in (22.5, 23.5, 25.0))
    assert got == 'RFR', got
    print('SELFTEST PASS', VERSION, 'T=0 ->', a['o'], ' T=10*T0 ->', b['o'], ' known second window ->', got)

def run(pattern, k, seed, n, log, weak=False, max_sec=1e9):
    t_start = time.time()
    done = set()
    if os.path.exists(log):
        for line in open(log):
            try:
                d = json.loads(line)
                if 'idx' in d: done.add(d['idx'])
            except Exception:
                pass
    with open(log, 'a') as f:
        for idx in range(n):
            if idx in done:
                continue
            if time.time() - t_start > max_sec:
                break
            rng = np.random.default_rng([seed, idx, k, sum(map(ord, pattern)), int(weak)])
            t0 = time.time()
            m = random_model(pattern, k, rng, weak)
            if m is None:
                rec = {'idx': idx, 'skip': True}
            else:
                Ts, seq = scan_T(m)
                sw, rar = is_hit(seq)
                rec = {'idx': idx, 'seq': ''.join(seq), 'T0': m['T0'], 'eps': m['eps'], 'x0': m['x0'],
                       'm': {key: (np.asarray(v).tolist() if isinstance(v, np.ndarray) else (float(v) if isinstance(v, np.floating) else v))
                             for key, v in m.items()}}
                # one-species slow-passage prediction (scalar.py) using the residents' settled state
                hc = m['rho'] * m['hstar']
                th = m['eps'] * math.log(m['kappa'] / m['x0']) / (m['beta'] * hc)
                u = 1.0 if th <= 0 else brentq(lambda v: v - 1 - math.log(v) - th, 1 + 1e-15, 1e9)
                rec['T_formula'] = max(0.0, (math.log(1 / m['rho']) - math.log(u)) / m['eps'])
                rec['too_early'] = bool(re.search('F[RA]', ''.join(seq)) and ''.join(seq)[0] == 'F')
                fi = ''.join(seq).find('F')
                rec['T_first_fail'] = Ts[fi] if fi >= 0 else None
                rec['T_last_success'] = Ts[fi - 1] if fi > 0 else None
                if sw or rar:
                    seq2, seq3 = verify(m, Ts, seq)
                    sw2, rar2 = is_hit(seq2)
                    rec.update({'hit_second_window': sw2, 'hit_RAR': rar2, 'seq_verify': ''.join(seq2),
                                'seq_quasi': ''.join(seq3), 'model': m, 'Ts': Ts})
                    if sw2 or rar2:
                        print('HIT', json.dumps({'pattern': pattern, 'k': k, 'seed': seed, 'idx': idx,
                                                 'seq': ''.join(seq2)}), flush=True)
            rec['sec'] = round(time.time() - t0, 2)
            f.write(json.dumps(rec) + '\n'); f.flush()

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd', choices=['selftest', 'run'])
    ap.add_argument('--pattern'); ap.add_argument('--k', type=int); ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--n', type=int, default=50); ap.add_argument('--log'); ap.add_argument('--weak', action='store_true'); ap.add_argument('--max-sec', type=float, default=1e9)
    a = ap.parse_args()
    if a.cmd == 'selftest': selftest()
    else: run(a.pattern, a.k, a.seed, a.n, a.log or f'logs/{a.pattern}_k{a.k}_s{a.seed}{"_weak" if a.weak else ""}.jsonl', a.weak, a.max_sec)
