"""Non-rigorous illustration for viable.py: step just past the certified supercritical Hopf point and simulate.

Moves the Hopf entry by a relative amount until the coexistence equilibrium is unstable (complex pair with
real part > 0), then integrates from several random positive starts and reports the cycle each start settles on:
period, and min / max of each species (relative to the equilibrium value 1).

    python3 sim_viable.py certs/viable/path_C_eaten_viable.json [--rel 0.02] [--starts 8]
"""
import json, argparse
import numpy as np
from scipy.integrate import solve_ivp


def run(cand, rel, starts, seed=0):
    c = json.load(open(cand))
    A0 = np.array([[float(x) for x in row] for row in c['A']])
    (i, j), = c['unknowns']
    for sgn in (1, -1):
        A = A0.copy()
        A[i, j] *= 1 + sgn * rel
        ev = np.linalg.eigvals(-A)
        if max(ev.real) > 0:
            break
    else:
        return {'error': 'no unstable side found'}
    r = A.sum(axis=1)
    f = lambda t, x: x * (r - A @ x)
    rng = np.random.default_rng(seed)
    w = 2 * np.pi / max(abs(ev.imag))
    out = []
    for _ in range(starts):
        x0 = np.exp(rng.uniform(np.log(0.2), np.log(5), 3))
        T = 400 * w
        sol = solve_ivp(f, (0, T), x0, method='LSODA', rtol=1e-10, atol=1e-12, dense_output=True)
        t = np.linspace(0.8 * T, T, 40000)
        X = sol.sol(t)
        # period from upward crossings of species 1 through its mean
        m = X[0].mean()
        up = t[1:][(X[0][:-1] < m) & (X[0][1:] >= m)]
        per = float(np.diff(up).mean()) if len(up) > 2 else float('nan')
        out.append({'start': x0.round(3).tolist(), 'period': round(per, 4),
                    'min': X.min(axis=1).round(4).tolist(), 'max': X.max(axis=1).round(4).tolist()})
    return {'moved_entry': [i, j], 'relative_move': sgn * rel, 'eigs': [complex(e).__repr__() for e in ev],
            'growth_rates': r.round(4).tolist(), 'runs': out}


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cand')
    ap.add_argument('--rel', type=float, default=0.02)
    ap.add_argument('--starts', type=int, default=8)
    a = ap.parse_args()
    print(json.dumps(run(a.cand, a.rel, a.starts), indent=1))
