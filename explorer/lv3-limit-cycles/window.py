"""How wide is the strength window?  Monte Carlo companion to the role table (ledger/lv3-cycle-forever.md, LV3-V3).

For one 3-species sign pattern (all species self-limited), draw random interaction strengths and a random
coexistence equilibrium, and classify each community:
  not_permanent  Hofbauer's permanence test fails (some species can be lost, or populations can blow up).
                 The test is sufficient, not necessary, so this slightly overcounts losses.
  steady         permanent, coexistence equilibrium stable (no sustained cycle near it)
  cycle          permanent, equilibrium unstable, and the simulated attractor is a periodic orbit
  complex        permanent, equilibrium unstable, attractor not periodic within the test (chaos or long period)
  numerical_fail the integrator failed (reported, never counted as a cycle)
For 'cycle' we also record the lowest density reached (relative to equilibrium): a cycle that dips to 1e-4 of
equilibrium is mathematically persistent but ecologically fragile; 'robust_cycle' counts cycles staying >= 0.05.
The "window" for cycling forever is the fraction classed 'cycle'. NUMERICAL ESTIMATE, not a proof.

Sampling (fixed, so chunks are comparable):
  |A_ij| for every nonzero entry (diagonal included) ~ 10^U(-1, 1);  equilibrium x*_i ~ 10^U(-0.5, 0.5);
  growth rates r = A x* (so a positive coexistence equilibrium always exists).

    python3 window.py <pattern> --n 2000 --seed S [--log logs/window/<pattern>_s<S>.json]
    python3 window.py selftest
"""
import sys, json, argparse, time
import numpy as np
from scipy.integrate import solve_ivp
from viable import viable_float
from patterns import PATTERNS

VERSION = 'window.py v1'


def classify_attractor(A, rng):
    """A in equilibrium-at-1 form; equilibrium already known unstable.
    Integrates in log coordinates u = log y (robust near the boundary). Returns (kind, period, min density)."""
    r = A.sum(axis=1)
    g = lambda t, u: r - A @ np.exp(np.clip(u, -700, 40))
    ev = np.linalg.eigvals(-A)
    w = max(abs(ev.imag)) or 1.0
    T0 = 2 * np.pi / w
    u0 = 0.05 * rng.standard_normal(3)
    try:
        sol = solve_ivp(g, (0, 300 * T0), u0, method='LSODA', rtol=1e-9, atol=1e-10)
        u0 = sol.y[:, -1]
        sol2 = solve_ivp(g, (0, 200 * T0), u0, method='LSODA', rtol=1e-9, atol=1e-10, dense_output=True)
    except Exception:
        return 'numerical_fail', None, None
    if sol.status != 0 or sol2.status != 0 or not np.all(np.isfinite(sol2.y)) or sol2.y.max() > 30:
        return 'numerical_fail', None, None
    t = np.linspace(0, 200 * T0, 200 * 200)
    Y = np.exp(sol2.sol(t))
    s = Y[0] - 1.0
    idx = np.where((s[:-1] < 0) & (s[1:] >= 0))[0]
    if len(idx) < 6:
        return 'complex', None, float(Y.min())
    tc = t[idx] - s[idx] * (t[idx + 1] - t[idx]) / (s[idx + 1] - s[idx])
    yc = Y[1, idx] + (Y[1, idx + 1] - Y[1, idx]) * (tc - t[idx]) / (t[idx + 1] - t[idx])
    if np.ptp(yc) / max(1e-12, abs(yc).mean()) < 1e-3:
        return 'cycle', float(np.diff(tc).mean()), float(Y.min())
    for k in (2, 3, 4):                               # period-k orbits (k <= 4) also count as cycles
        if len(yc) > 3 * k and max(np.ptp(yc[j::k]) for j in range(k)) / abs(yc).mean() < 1e-3:
            return 'cycle', float(np.diff(tc[::k]).mean()), float(Y.min())
    return 'complex', None, float(Y.min())


def run(pattern, n, seed):
    s = np.array(PATTERNS[pattern]['A'])
    rng = np.random.default_rng(seed)
    import random
    prng = random.Random(seed)
    counts = {'not_permanent': 0, 'steady': 0, 'cycle': 0, 'complex': 0, 'numerical_fail': 0}
    cyc_examples, periods, mins, blow = [], [], [], []
    for k in range(n):
        A = s * 10 ** rng.uniform(-1, 1, (3, 3))
        xs = 10 ** rng.uniform(-0.5, 0.5, 3)
        Ab = A * xs[None, :]                         # equilibrium-at-1 form: y = x / x*
        if viable_float(Ab.tolist(), prng) is None:
            counts['not_permanent'] += 1
            continue
        if max(np.linalg.eigvals(-Ab).real) < 0:
            counts['steady'] += 1
            continue
        kind, per, mn = classify_attractor(Ab, rng)
        if kind == 'numerical_fail':
            blow.append({'A': A.round(6).tolist(), 'xstar': xs.round(6).tolist()})
        counts[kind] += 1
        if kind == 'cycle':
            periods.append(per); mins.append(mn)
            if len(cyc_examples) < 3:
                cyc_examples.append({'A': A.round(6).tolist(), 'xstar': xs.round(6).tolist(), 'period': per,
                                     'min_rel_density': mn})
    return {'version': VERSION, 'pattern': pattern, 'eco': PATTERNS[pattern]['eco'], 'n': n, 'seed': seed,
            'counts': counts, 'cycle_fraction': counts['cycle'] / n,
            'robust_cycle_fraction': sum(m >= 0.05 for m in mins) / n,
            'median_min_rel_density_on_cycle': float(np.median(mins)) if mins else None,
            'examples': cyc_examples, 'numerical_fails': blow[:5]}


if __name__ == '__main__':
    if sys.argv[1:2] == ['selftest']:
        r = run('path_C_eaten', 200, 1)
        ok = sum(r['counts'].values()) == 200
        print(('SELFTEST PASS ' if ok else 'SELFTEST FAIL ') + VERSION + ' ' + json.dumps(r['counts']))
        sys.exit(0 if ok else 1)
    ap = argparse.ArgumentParser()
    ap.add_argument('pattern')
    ap.add_argument('--n', type=int, default=2000)
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--log')
    a = ap.parse_args()
    t0 = time.time()
    res = run(a.pattern, a.n, a.seed)
    res['seconds'] = round(time.time() - t0, 1)
    out = json.dumps(res, indent=1)
    if a.log:
        open(a.log, 'w').write(out)
    print(out)
