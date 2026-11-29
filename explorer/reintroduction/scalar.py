"""Reintroduction window for one species with a slowly decaying habitat (reduced model).

    x' = x (a + b h - c x)           species density x; per-capita growth rises with habitat h
    h' = eps (x/(x + kappa) - h)      habitat is maintained by the species and decays without it

a < 0: with no habitat left the species cannot grow (niche gone).  h_c = -a/b is the habitat level at which a
rare individual just breaks even.  The species is removed at time 0 (prior state x*, h*), habitat decays as
h* exp(-eps t), and x0 individuals are released after an absence of T.

Prediction (slow-passage / entry-exit argument, see README):  release succeeds iff
    u - 1 - ln u > theta,   u = h_T / h_c,   theta = eps ln(X / x0) / (b h_c)
so the critical absence time is
    T* = (1/eps) [ ln(h*/h_c) - ln u*(theta) ],   u* = root > 1 of u - 1 - ln u = theta.
X is an O(kappa) take-off density; as x0 -> 0 only ln(1/x0) matters.
"""
import math, sys, json
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

def prior(a, b, c, kappa):
    # x* = (a + b h)/c, h = x/(x+kappa): solve for the upper (stable) root
    f = lambda x: x - (a + b * x / (x + kappa)) / c
    xs = np.linspace(1e-9, (a + b) / c + 1, 20001)
    v = f(xs); roots = [brentq(f, xs[i], xs[i+1]) for i in range(len(xs)-1) if v[i]*v[i+1] < 0]
    x = max(roots); return x, x / (x + kappa)

def released(T, x0, a, b, c, kappa, eps, hstar, tmax=None):
    """Simulate in log density.  Returns True if the species re-establishes."""
    hT = hstar * math.exp(-eps * T)
    tmax = tmax or 40.0 / eps
    def rhs(t, z):
        y, h = z; x = math.exp(y)
        return [a + b*h - c*x, eps*(x/(x+kappa) - h)]
    ev_up = lambda t, z: z[0] - math.log(0.5 * (a + b) / c if a + b > 0 else 1.0)
    ev_up.terminal = True
    ev_dn = lambda t, z: z[0] - (math.log(x0) - 30)
    ev_dn.terminal = True
    s = solve_ivp(rhs, (0, tmax), [math.log(x0), hT], events=[ev_up, ev_dn], rtol=1e-10, atol=1e-12, method='LSODA')
    return len(s.t_events[0]) > 0

def tstar_sim(x0, p, lo=0.0, hi=None):
    a, b, c, kappa, eps = p
    xs, hs = prior(a, b, c, kappa)
    hc = -a / b
    hi = hi or math.log(hs / hc) / eps + 5 / eps
    if not released(lo, x0, *p, hs): return 0.0
    assert not released(hi, x0, *p, hs)
    for _ in range(60):
        m = 0.5 * (lo + hi)
        if released(m, x0, *p, hs): lo = m
        else: hi = m
    return 0.5 * (lo + hi)

def ustar(theta):
    if theta <= 0: return 1.0
    return brentq(lambda u: u - 1 - math.log(u) - theta, 1.0 + 1e-15, 1e6)

def tstar_formula(x0, p, X):
    a, b, c, kappa, eps = p
    xs, hs = prior(a, b, c, kappa); hc = -a / b
    theta = eps * math.log(X / x0) / (b * hc)
    return max(0.0, (math.log(hs / hc) - math.log(ustar(theta))) / eps)

def main():
    p = (-0.5, 2.0, 1.0, 0.2, 0.01)    # a, b, c, kappa, eps
    a, b, c, kappa, eps = p
    xs, hs = prior(a, b, c, kappa)
    out = {'params': dict(a=a, b=b, c=c, kappa=kappa, eps=eps), 'prior': [xs, hs], 'hc': -a/b,
           'T0_no_release_size': math.log(hs/(-a/b))/eps, 'rows': []}
    for k in [3, 4, 6, 8, 12, 16, 24, 32, 48, 64]:
        x0 = math.exp(-k)
        ts = tstar_sim(x0, p)
        out['rows'].append({'x0': x0, 'ln1_over_x0': -math.log(x0), 'Tstar_sim': ts,
                            'Tstar_formula_X=kappa': tstar_formula(x0, p, kappa)})
    print(json.dumps(out, indent=1))

if __name__ == '__main__':
    main()
