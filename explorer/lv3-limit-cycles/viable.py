"""Smallest webs that cycle forever: a stable limit cycle in which every species persists.  (ledger/lv3-cycle-forever.md)

For a 3-species sign pattern (all species self-limited) we look for parameters where
  (a) the coexistence equilibrium (1,1,1) is at a SUPERCRITICAL Hopf point (L1 < 0), so a stable limit cycle is
      born when the equilibrium loses stability (the third eigenvalue is -trace(A) < 0, so the cycle attracts);
  (b) the community is PERMANENT (no species can be driven extinct, from any positive start), proved by
      Hofbauer's criterion for Lotka-Volterra systems (Hofbauer-Sigmund 1998, Thm 13.6.1; Jansen 1987):
        dissipative, and some p >> 0 has  p . (r - A xhat) > 0  at every equilibrium xhat on the boundary.
      Dissipativity is proved by finding d >> 0 with the symmetric part of diag(d) A strictly copositive
      (Hadeler / Chang-Sederberg 3x3 test), so  d/dt sum d_i x_i <= c|x| - eps|x|^2.
Both (b)-inequalities are strict, so they hold on a neighbourhood of the Hopf point. Together with the classical
Hopf theorem this proves: for parameters just past the Hopf point (same sign pattern), there is an orbitally
stable limit cycle inside the positive orthant AND the system is permanent.

    python3 viable.py search <pattern-name|json> out.json [--seed N] [--tries N]   # find a witness
    python3 viable.py check  cand.json [--rad 15]      # rigorous permanence + dissipativity check (python-flint)
    python3 viable.py all                              # run the whole 18-pattern table from certs/viable/
(Then python3 cert.py cand.json --rad 25 --prec 300 certifies the Hopf point and the sign of L1.)
"""
import sys, json, random, argparse, itertools, glob, subprocess
import numpy as np
import mpmath
from scipy.optimize import linprog

EDGES = [(0, 1), (0, 2), (1, 2)]
SUBSETS = [I for k in range(3) for I in itertools.combinations(range(3), k)]   # proper faces, incl. empty


# ---------------------------------------------------------------- floating point (search) -------------------
def boundary_eq_float(A):
    A = np.array(A, dtype=float)
    r = A.sum(axis=1)                                   # growth rates: equilibrium at (1,1,1)
    out = []
    for I in SUBSETS:
        x = np.zeros(3)
        if I:
            M = A[np.ix_(I, I)]
            if abs(np.linalg.det(M)) < 1e-12 * max(1, np.abs(M).max() ** len(I)):
                return None                              # degenerate face: don't use
            x[list(I)] = np.linalg.solve(M, r[list(I)])
        if (x >= -1e-12).all():
            out.append(x)
    return out


def lp_weights(A, eqs):
    A = np.array(A, dtype=float)
    r = A.sum(axis=1)
    V = [r - A @ x for x in eqs]                        # invasion vectors at boundary equilibria
    # maximise t s.t. p.v >= t, sum p = 1, p_i >= 1e-3
    c = np.array([0, 0, 0, -1.0])
    A_ub = [[-v[0], -v[1], -v[2], 1.0] for v in V]
    res = linprog(c, A_ub=A_ub, b_ub=[0] * len(V), A_eq=[[1, 1, 1, 0]], b_eq=[1],
                  bounds=[(1e-3, 1)] * 3 + [(None, None)])
    if not res.success:
        return None, -1
    p = res.x[:3]
    margin = min(p @ v / (np.linalg.norm(v) + 1e-300) for v in V)
    return p, margin


def copositive3(M):
    """Strict copositivity of a symmetric 3x3 matrix (Chang-Sederberg 1994); works on floats or arb."""
    sq = lambda z: z.sqrt() if hasattr(z, 'sqrt') else z ** 0.5
    m11, m22, m33 = M[0][0], M[1][1], M[2][2]
    if not (m11 > 0 and m22 > 0 and m33 > 0):
        return False
    a = M[0][1] + sq(m11 * m22)
    b = M[0][2] + sq(m11 * m33)
    c = M[1][2] + sq(m22 * m33)
    if not (a > 0 and b > 0 and c > 0):
        return False
    return bool(sq(m11 * m22 * m33) + M[0][1] * sq(m33) + M[0][2] * sq(m22) + M[1][2] * sq(m11)
                + sq(2 * a * b * c) > 0)


def find_d(A, rng, tries=400):
    A = np.array(A, dtype=float)
    cands = [np.ones(3)]
    # balance predation links along a spanning set: d_i A_ij = -d_j A_ji
    for order in itertools.permutations(EDGES):
        d = np.ones(3); fixed = {0}
        for _ in range(3):
            for (i, j) in order:
                if A[i][j] * A[j][i] < 0:
                    if i in fixed and j not in fixed:
                        d[j] = -d[i] * A[i][j] / A[j][i]; fixed.add(j)
                    elif j in fixed and i not in fixed:
                        d[i] = -d[j] * A[j][i] / A[i][j]; fixed.add(i)
        cands.append(d)
    cands += [np.exp(np.array([rng.uniform(-6, 6) for _ in range(3)])) for _ in range(tries)]
    for d in cands:
        DA = np.diag(d) @ A
        M = (DA + DA.T) / 2
        if copositive3(M.tolist()):
            return d
    return None


def viable_float(A, rng):
    eqs = boundary_eq_float(A)
    if eqs is None:
        return None
    p, margin = lp_weights(A, eqs)
    if p is None or margin <= 1e-6:
        return None
    d = find_d(A, rng)
    if d is None:
        return None
    return p, d, margin


# ---------------------------------------------------------------- search ------------------------------------
def search(s, seed, tries, want=1):
    from hopf_witness import find
    from focus import focus_quantities, MpRing
    rng = random.Random(seed)
    stats = {'hopf': 0, 'super': 0, 'perm': 0, 'both': 0}
    found = []
    for _ in range(tries):
        r = find(s, rng, tries=1)
        if r is None:
            continue
        B, ij, L1 = r
        stats['hopf'] += 1
        Af = [[float(x) for x in row] for row in B]
        v = viable_float(Af, rng)
        sup = L1 < 0
        stats['super'] += sup
        stats['perm'] += v is not None
        if sup and v is not None:
            stats['both'] += 1
            found.append((B, ij, float(L1), v))
            if len(found) >= want:
                break
    return found, stats


def write_cand(s, B, ij, out):
    c = {'pattern': s, 'A': [[mpmath.nstr(x, 70) for x in row] for row in B], 'order': 1, 'unknowns': [list(ij)]}
    json.dump(c, open(out, 'w'))


# ---------------------------------------------------------------- rigorous check ----------------------------
def check(cand, rad_exp=15, prec=300):
    import flint
    from flint import arb, arb_mat
    flint.ctx.prec = prec
    c = json.load(open(cand))
    A = [[arb(x) for x in row] for row in c['A']]
    for (i, j) in c['unknowns']:                    # the certified Hopf entry lies in this ball
        A[i][j] = A[i][j] + arb(0, arb(10) ** (-rad_exp))
    r = [A[i][0] + A[i][1] + A[i][2] for i in range(3)]
    eqs, invs = [], []
    for I in SUBSETS:
        x = [arb(0)] * 3
        if I:
            M = arb_mat([[A[i][j] for j in I] for i in I])
            sol = M.solve(arb_mat([[r[i]] for i in I]))
            for t, i in enumerate(I):
                x[i] = sol[t, 0]
        # every component must be certified >= 0 (feasible) or one certified < 0 (infeasible)
        if any(xi < 0 for xi in x):
            continue
        if not all(xi >= 0 or xi == 0 for xi in x):
            return {'ok': False, 'why': f'sign of boundary equilibrium on face {I} undetermined'}
        eqs.append((I, x))
        invs.append([r[i] - sum(A[i][j] * x[j] for j in range(3)) for i in range(3)])
    # weights p: solve the LP in floats, round to a simple rational vector, verify in ball arithmetic
    Af = [[float(x) for x in row] for row in c['A']]
    pf, _ = lp_weights(Af, [np.array([float(xi.mid()) for xi in x]) for _, x in eqs])
    if pf is None:
        return {'ok': False, 'why': 'LP infeasible'}
    p = [arb(str(round(float(q), 6))) for q in pf]
    vals = [sum(p[i] * v[i] for i in range(3)) for v in invs]
    perm_ok = all(v > 0 for v in vals) and all(q > 0 for q in p)
    d = find_d(Af, random.Random(0))
    if d is None:
        return {'ok': False, 'why': 'no copositive diag(d) A found'}
    d = [arb(str(float('%.6g' % q))) for q in d]
    M = [[(d[i] * A[i][j] + d[j] * A[j][i]) / 2 for j in range(3)] for i in range(3)]
    diss_ok = copositive3(M)
    return {
        'ok': bool(perm_ok and diss_ok),
        'permanence_weights_p': [q.str(6) for q in p],
        'boundary_equilibria': [{'face': list(I), 'x': [xi.str(8) for xi in x],
                                 'p.(r-Ax)': v.str(8)} for (I, x), v in zip(eqs, vals)],
        'dissipativity_d': [q.str(6) for q in d],
        'dissipative': bool(diss_ok), 'permanent_criterion': bool(perm_ok),
    }


def resolve(name):
    if name.startswith('['):
        return json.loads(name)
    from patterns import PATTERNS
    return PATTERNS[name]['A']


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('cmd')
    ap.add_argument('args', nargs='*')
    ap.add_argument('--seed', type=int, default=1)
    ap.add_argument('--tries', type=int, default=300)
    ap.add_argument('--rad', type=int, default=15)
    a = ap.parse_args()
    if a.cmd == 'search':
        s = resolve(a.args[0])
        found, stats = search(s, a.seed, a.tries)
        print(json.dumps({'stats': stats}))
        if found:
            B, ij, L1, (p, d, margin) = found[0]
            write_cand(s, B, ij, a.args[1])
            print(json.dumps({'L1': L1, 'unknown': ij, 'p': p.tolist(), 'd': d.tolist(), 'margin': margin}))
    elif a.cmd == 'all':
        for f in sorted(glob.glob('certs/viable/*_viable.json')):
            cr = subprocess.run([sys.executable, 'cert.py', f, '--rad', '25', '--prec', '300'], capture_output=True, text=True)
            hopf = json.loads(cr.stdout)
            ck = check(f, a.rad)
            print(f"{f:45s} hopf certified={hopf['certified']} L1={hopf['Lk']}  permanent+dissipative={ck['ok']}")
    elif a.cmd == 'check':
        print(json.dumps(check(a.args[0], a.rad), indent=1))
