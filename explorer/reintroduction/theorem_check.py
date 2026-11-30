"""Numerical illustration of Theorem RW-1 (ledger/reintroduction-window-proof.md).
With release size x0 = exp(-theta/eps), eps * T*(eps) should converge to tau*(theta) = ln(h*/h_T*),
where G(h_T*) = theta and G(h) = a ln(h/h_s) + b (h - h_s)."""
import math
from scipy.optimize import brentq
import scalar as S

def saddle_node(a, b, c, kappa):
    # interior equilibria: x = (a + b h)/c and h = x/(x + kappa)  <=>  roots of (a+bh)/c = kappa h/(1-h)
    f = lambda h: (a + b * h) / c - kappa * h / (1 - h)
    hs = [i / 20000 for i in range(1, 20000)]
    r = [brentq(f, hs[i], hs[i + 1]) for i in range(len(hs) - 1) if f(hs[i]) * f(hs[i + 1]) < 0]
    assert len(r) == 2, r
    return r[0], r[1]

def tau_star(theta, a, b, c, kappa):
    h_s, h_n = saddle_node(a, b, c, kappa)
    G = lambda h: a * math.log(h / h_s) + b * (h - h_s)
    if G(h_n) <= theta:
        return 0.0
    return math.log(h_n / brentq(lambda h: G(h) - theta, h_s, h_n))

if __name__ == '__main__':
    for (a, b, c, kappa) in [(-0.5, 2.0, 1.0, 0.2), (-1.0, 3.0, 0.5, 0.5)]:
        for theta in (0.1, 0.3):
            ts = tau_star(theta, a, b, c, kappa)
            row = []
            for eps in (0.02, 0.01, 0.005, 0.0025, 0.00125):
                x0 = math.exp(-theta / eps)
                row.append((eps, round(eps * S.tstar_sim(x0, (a, b, c, kappa, eps)), 4)))
            print(f'a={a} b={b} c={c} kappa={kappa} theta={theta}: tau*={ts:.4f}  eps*T*: {row}')
