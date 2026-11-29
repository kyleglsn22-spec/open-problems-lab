"""The reintroduction-window formula and a check against the 3-species simulations.

One species (scalar.py) and, by the same argument, a 3-species web whose residents have settled before release:

  lambda(h) = invasion growth rate of a rare returning species at habitat level h (linear: mu + beta (h - h*))
  h_s       = habitat level of the 'rebuild threshold': the saddle equilibrium where the returning species is
              present but too sparse to keep its habitat from decaying (second root of h = H(x_k(h)))
  x_s       = its density there

Release after absence T (habitat h_T = h* exp(-eps T)) succeeds iff
      integral_{h_s}^{h_T} lambda(h)/h dh  >=  eps * ln(x_s / x0)
i.e.  mu' ln(h_T/h_s) + beta (h_T - h_s) >= eps ln(x_s/x0),   mu' = mu - beta h*.
Small-eps form:  T*  ~=  (1/eps) ln(h*/h_s)  -  ln(x_s/x0) / lambda(h_s)
  = time for the habitat to fall to the rebuild threshold, minus the time the released group needs to grow from
    its release size to take-off size at that habitat level.
"""
import json, math, sys, glob, re
import numpy as np
from scipy.optimize import brentq
import lv3reintro as L

def window(m):
    A = np.array(m['A']); k = m['k']; beta, hs_, eps, kappa, x0 = m['beta'], m['hstar'], m['eps'], m['kappa'], m['x0']
    q = np.linalg.inv(A)[k, k]
    if beta * q * hs_ <= 1:
        return None  # no rebuild-threshold saddle on the coexistence branch
    h_s = 1 - 1 / (beta * q * hs_)
    x_s = 1 + beta * q * (h_s - hs_)
    if not (0 < h_s < hs_) or x_s <= 0:
        return None
    mu = m['mu']; a = mu - beta * hs_
    lam_s = a + beta * h_s
    G = lambda hT: a * math.log(hT / h_s) + beta * (hT - h_s) - eps * math.log(x_s / x0)
    if G(hs_) < 0:
        return {'h_s': h_s, 'x_s': x_s, 'T_star': 0.0}
    hT = h_s if G(h_s * (1 + 1e-12)) >= 0 else brentq(G, h_s * (1 + 1e-12), hs_)
    return {'h_s': h_s, 'x_s': x_s, 'lam_s': lam_s, 'T_star': math.log(hs_ / hT) / eps,
            'T_star_small_eps': math.log(hs_ / h_s) / eps - math.log(x_s / x0) / lam_s}

def main(files, weak=False):
    rows = []
    for fn in files:
        mm = re.search(r'_s(\d+)_(tri\d\d|path_\w+?)_k(\d)', fn)
        seed, pat, k = int(mm.group(1)), mm.group(2), int(mm.group(3))
        for line in open(fn):
            d = json.loads(line)
            if 'seq' not in d or re.sub(r'(.)\1+', r'\1', d['seq']) != 'RF':
                continue
            m = d.get('m')
            if m is None:
                rng = np.random.default_rng([seed, d['idx'], k, sum(map(ord, pat)), 0])
                m = L.random_model(pat, k, rng)
            w = window(m)
            if w is None or w['T_star'] == 0:
                continue
            mid = 0.5 * (d['T_last_success'] + d['T_first_fail']); half = 0.5 * (d['T_first_fail'] - d['T_last_success'])
            rows.append({'pat': pat, 'k': k, 'idx': d['idx'], 'T_sim': mid, 'grid_half_width': half,
                         'T_formula': w['T_star'], 'T_naive_breakeven': d['T0'], 'eps': m['eps']})
    err = sorted(abs(r['T_formula'] - r['T_sim']) / r['T_sim'] for r in rows)
    naive = sorted(abs(r['T_naive_breakeven'] - r['T_sim']) / r['T_sim'] for r in rows)
    n = len(err)
    q = lambda v, f: v[min(n - 1, int(f * n))]
    print(json.dumps({'n': n, 'formula_rel_err_median': q(err, .5), 'formula_rel_err_90': q(err, .9),
                      'naive_breakeven_rel_err_median': q(naive, .5), 'naive_rel_err_90': q(naive, .9)}, indent=1))
    return rows

if __name__ == '__main__':
    main(sys.argv[1:])
