"""Certify a Hopf point with nonzero first Lyapunov coefficient in a 5-species Lotka-Volterra web.

Model and conventions as in cert4.py: x_i' = -x_i sum_j A_ij (x_j - 1), Jacobian J = -A at (1,..,1).
char poly of J: l^5 + c1 l^4 + c2 l^3 + c3 l^2 + c4 l + c5 (c_k = sums of principal minors of A).
l = i w is a root iff  E1 = c1 s^2 - c3 s + c5 = 0  and  E2 = s^2 - c2 s + c4 = 0,  s = w^2 > 0.
Unknowns: one free entry t of A and s. A Krawczyk box for (E1, E2) proves a unique simple zero; the Jacobian
being invertible there gives a transversal crossing as t varies. On the box we also check: signs of all
entries, s > 0, the other three eigenvalues are off the imaginary axis (q = l^3 + c1 l^2 + (c2 - s) l + (c3 - c1 s):
q(0) != 0 and c1 (c2 - s) != c3 - c1 s), and L1 != 0 (focusn.focus_quantities). Then Hopf's theorem gives a
limit cycle born at the coexistence point (a stable one if L1 < 0 and q is Hurwitz).

    python3 cert5.py cand.json [--prec 300 --rad 30]
cand.json: {"pattern": 5x5 signs, "A": 5x5 decimal strings, "unknown": [i, j], "s": "omega^2 guess"}
"""
import sys, json, argparse
import flint
from flint import acb, arb, acb_mat
from focusn import focus_quantities, principal_coeffs, AcbRing
from cert4 import Dual


def eqs(Avals, unk, t, s):
    i, j = unk
    A = [[Dual.lift(acb(Avals[r][c]), 2) for c in range(5)] for r in range(5)]
    A[i][j] = Dual(acb(t), [acb(1), acb(0)])
    S = Dual(acb(s), [acb(0), acb(1)])
    c1, c2, c3, c4, c5 = principal_coeffs(A)
    return [c1 * S * S - c3 * S + c5, S * S - c2 * S + c4], (c1, c2, c3, c4, c5)


def certify(cand, prec=300, rad=30):
    flint.ctx.prec = prec
    P = cand['pattern']; Av = [[arb(x) for x in r] for r in cand['A']]; unk = tuple(cand['unknown'])
    m = [Av[unk[0]][unk[1]], arb(cand['s'])]
    for _ in range(8):
        E, _ = eqs(Av, unk, m[0], m[1])
        J = acb_mat([[e.g[0], e.g[1]] for e in E]); F = acb_mat([[e.v] for e in E])
        dx = J.solve(F)
        m = [arb((acb(m[k]) - dx[k, 0]).real.mid()) for k in range(2)]
    r = arb(10) ** (-rad)
    E, _ = eqs(Av, unk, m[0], m[1])
    Fm = acb_mat([[e.v] for e in E])
    C = acb_mat([[e.g[0].mid(), e.g[1].mid()] for e in E]).inv()
    C = acb_mat([[acb(C[a, b].real.mid()) for b in range(2)] for a in range(2)])
    X = [m[k] + arb(0, 1) * r for k in range(2)]
    EX, (c1, c2, c3, c4, c5) = eqs(Av, unk, X[0], X[1])
    JX = acb_mat([[e.g[0], e.g[1]] for e in EX])
    Id = acb_mat([[1, 0], [0, 1]])
    K = acb_mat([[acb(m[0])], [acb(m[1])]]) - C * Fm + (Id - C * JX) * acb_mat([[acb(X[0] - m[0])], [acb(X[1] - m[1])]])
    inside = all((K[k, 0].real - m[k]).abs_upper() < r and abs(K[k, 0].imag).abs_upper() < r for k in range(2))
    Ab = [[Av[a][b] for b in range(5)] for a in range(5)]; Ab[unk[0]][unk[1]] = X[0]
    sg = lambda x, p: (x > 0) if p > 0 else ((x < 0) if p < 0 else x == 0)
    signs = all(sg(Ab[a][b], P[a][b]) for a in range(5) for b in range(5))
    s = X[1]
    cr = lambda z: z.v.real
    q0 = cr(c3) - cr(c1) * s
    hq = cr(c1) * (cr(c2) - s) - q0
    nz = lambda x: bool(x > 0 or x < 0)
    L1 = focus_quantities([[acb(x) for x in row] for row in Ab], 1, AcbRing(prec), omega2=acb(s))[0].real
    hurwitz = bool(cr(c1) > 0 and (cr(c2) - s) > 0 and q0 > 0 and hq > 0)
    out = {'krawczyk_inside': bool(inside), 'signs_ok': bool(signs), 'omega2_positive': bool(s > 0),
           'other_eigs_off_axis': nz(q0) and nz(hq), 'L1_nonzero': nz(L1), 'L1': L1.str(10),
           'omega2': s.str(10), 'other_three_stable': hurwitz, 'unknown': list(unk),
           'entry': X[0].str(30), 'prec_bits': prec, 'box_radius': f'1e-{rad}'}
    out['certified'] = all(out[k] for k in ('krawczyk_inside', 'signs_ok', 'omega2_positive', 'other_eigs_off_axis', 'L1_nonzero', 'other_three_stable'))
    return out


if __name__ == '__main__':
    ap = argparse.ArgumentParser(); ap.add_argument('cand'); ap.add_argument('--prec', type=int, default=300)
    ap.add_argument('--rad', type=int, default=30); a = ap.parse_args()
    print(json.dumps(certify(json.load(open(a.cand)), a.prec, a.rad), indent=1))
