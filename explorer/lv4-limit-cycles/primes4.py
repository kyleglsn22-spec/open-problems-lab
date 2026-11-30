"""'Prime' oscillating 4-species Lotka-Volterra webs (ledger/lv4-limit-cycles.md, LV4-P1).

A web is PRIME if it can oscillate but no smaller web inside it can: no 3-species sub-web and no web
obtained by deleting one link. This script enumerates all 785 sign patterns of a 4-species community
(each pair: none, competition, mutualism, predation either way; every species self-limited), up to relabelling,
and keeps those that are
  * not provably calm themselves, and
  * whose four 3-species sub-webs are all provably calm (LV3-B2: balanced, or predation-only forest).
'NEVER' (no transversally stable Hopf point, for any magnitudes):
  * balanced (some sign flip s gives s_i s_j A_ij <= 0): after the flip the Jacobian is a Metzler matrix, whose
    rightmost eigenvalue is real (Perron-Frobenius), so a purely imaginary pair never comes with all other eigenvalues
    stable. In 3 species balanced webs have no periodic orbit at all (LV3-B1, Stokes in R^3); in 4+ species that
    global statement is NOT claimed (balanced connected webs are monotone systems: no stable periodic orbit, Hirsch);
    balanced trees (competition/mutualism only, no loop) are symmetrizable, V = sum d_i r_i x_i - 1/2 x^T D A x is a
    strict Lyapunov function in any dimension, so they are globally calm;
  * predation-only forest (Volterra's Lyapunov function: globally stable equilibrium);
  * disconnected into two 2-species webs (planar LV with self-limitation has no cycles).
For each survivor it reports link-minimality and the certificate (cert4.py) or the numerical evidence.

    python3 primes4.py            # enumeration + certificate table
    python3 primes4.py --recert   # also re-run cert4.py on the three certificates (about a minute)
    python3 primes4.py --evidence # Nelder-Mead search for an unstable complex eigenvalue in the other squares
"""
import itertools, json, subprocess, sys, os
N = 4
EDGES = list(itertools.combinations(range(N), 2))
TYPES = {'0': (0, 0), 'C': (1, 1), 'M': (-1, -1), 'P>': (-1, 1), 'P<': (1, -1)}   # (A_ij, A_ji); P>: i eats j
HERE = os.path.dirname(os.path.abspath(__file__))


def matrix(ts):
    A = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
    for (i, j), t in zip(EDGES, ts):
        A[i][j], A[j][i] = TYPES[t]
    return A


def canon(A):
    n = len(A)
    return min(tuple(tuple(A[p[i]][p[j]] for j in range(n)) for i in range(n)) for p in itertools.permutations(range(n)))


def sub(A, S):
    return [[A[i][j] for j in S] for i in S]


def links(A):
    n = len(A)
    return [(i, j) for i in range(n) for j in range(i + 1, n) if A[i][j] or A[j][i]]


def components(n, L):
    par = list(range(n))
    def f(x):
        while par[x] != x:
            x = par[x]
        return x
    acyclic = True
    for i, j in L:
        a, b = f(i), f(j)
        if a == b:
            acyclic = False
        par[a] = b
    comps = {}
    for v in range(n):
        comps.setdefault(f(v), []).append(v)
    return list(comps.values()), acyclic


def balanced(A):
    n = len(A)
    return any(all(s[i] * s[j] * A[i][j] <= 0 for i in range(n) for j in range(n) if i != j)
               for s in itertools.product([1, -1], repeat=n))


def p_forest(A):
    L = links(A)
    return all(A[i][j] * A[j][i] < 0 for i, j in L) and components(len(A), L)[1]


def never(A):
    if balanced(A) or p_forest(A):
        return True
    comps, _ = components(len(A), links(A))
    return len(A) == 4 and all(len(c) <= 2 for c in comps)       # two decoupled planar systems


def desc(A):
    out = []
    for i, j in links(A):
        out.append({(1, 1): f'{i+1}-{j+1} compete', (-1, -1): f'{i+1}-{j+1} mutualists',
                    (-1, 1): f'{i+1} eats {j+1}', (1, -1): f'{j+1} eats {i+1}'}[(A[i][j], A[j][i])])
    return '; '.join(out)


CERTS = {}
for f in sorted(os.listdir(os.path.join(HERE, 'certs', 'primes'))):
    if f.endswith('_order2.json'):
        d = json.load(open(os.path.join(HERE, 'certs', 'primes', f)))
        CERTS[canon(d['pattern'])] = os.path.join('certs', 'primes', f)


def evidence(A, starts=300, seed=3):
    import numpy as np
    from scipy.optimize import minimize
    s = np.array(A, float); idx = np.nonzero(s); rng = np.random.default_rng(seed)
    def f(t):
        M = s.copy(); M[idx] = s[idx] * np.exp(np.clip(t, -12, 12)); M[0, 0] = 1
        ev = np.linalg.eigvals(-M); c = ev[np.abs(ev.imag) > 1e-6 * np.abs(ev).max()]
        return 10.0 if len(c) == 0 else -(c.real.max() / np.abs(ev).max())
    return -min(minimize(f, rng.normal(0, 2, len(idx[0])), method='Nelder-Mead',
                         options={'maxiter': 3000, 'xatol': 1e-8, 'fatol': 1e-12}).fun for _ in range(starts))


if __name__ == '__main__':
    pats = {}
    for ts in itertools.product(TYPES, repeat=len(EDGES)):
        A = matrix(ts)
        pats.setdefault(canon(A), A)
    nnever = sum(never(A) for A in pats.values())
    cands = []
    for c, A in pats.items():
        if never(A) or not all(never(sub(A, S)) for S in itertools.combinations(range(N), 3)):
            continue
        minimal = True
        for i, j in links(A):
            B = [r[:] for r in A]; B[i][j] = B[j][i] = 0
            minimal &= never(B)
        cands.append((c, A, minimal))
    print(f'{len(pats)} patterns up to relabelling; {nnever} excluded (NEVER); '
          f'{len(cands)} not excluded with every 3-species sub-web excluded:')
    for c, A, minimal in sorted(cands, key=lambda x: desc(x[1])):
        g = links(A)
        line = f'  {len(g)} links | {"link-minimal" if minimal else "NOT link-minimal"} | {desc(A):55s} | '
        if c in CERTS:
            line += f'PRIME: certified order-2 weak focus {CERTS[c]}'
            if '--recert' in sys.argv:
                r = subprocess.run([sys.executable, os.path.join(HERE, 'cert4.py'), os.path.join(HERE, CERTS[c]),
                                    '--rad', '25', '--prec', '400'], capture_output=True, text=True)
                line += ' [re-certified]' if '"certified": true' in r.stdout else ' [RE-CERT FAILED]'
        else:
            line += 'no Hopf point found'
            if '--evidence' in sys.argv:
                line += f' (largest scaled Re of a complex eigenvalue: {evidence(A):.2e})'
        print(line)


def prove_no_hopf(A):
    """Exact proof that the Hurwitz quantity H = c1 c2 c3 - c3^2 - c1^2 c4 of J = -A is > 0 for ALL positive
    magnitudes (diagonal included), so J never has a purely imaginary pair: no Hopf point, ever.
    Certificate: every negative monomial -2 m_v is paired with two positive monomials m_u, m_w with
    m_u m_w = m_v^2 (so m_u + m_w - 2 m_v = (sqrt m_u - sqrt m_w)^2 >= 0); the pairs are found by a small LP and the
    remainder is checked exactly to have only positive coefficients. Needs sympy and scipy."""
    import sympy as sp, numpy as np
    from scipy.optimize import linprog
    syms, M = [], sp.zeros(4, 4)
    for i in range(4):
        for j in range(4):
            if A[i][j]:
                v = sp.Symbol(f'a{i+1}{j+1}', positive=True); M[i, j] = A[i][j] * v; syms.append(v)
    lam = sp.Symbol('lam')
    c1, c2, c3, c4 = sp.Poly((lam * sp.eye(4) + M).det(), lam).all_coeffs()[1:]
    assert all(c > 0 for _, c in sp.Poly(sp.expand(c1), *syms).terms())
    assert all(c > 0 for _, c in sp.Poly(sp.expand(c3), *syms).terms())
    H = sp.Poly(sp.expand(c1 * c2 * c3 - c3 ** 2 - c1 ** 2 * c4), *syms)
    T = H.terms()
    pos = [(np.array(m), c) for m, c in T if c > 0]; neg = [(np.array(m), -c) for m, c in T if c < 0]
    cols = [(k, a, b) for k, (v, _) in enumerate(neg) for a, (u, _) in enumerate(pos) for b, (w, _) in enumerate(pos)
            if b >= a and (u + w == 2 * v).all()]
    Aub = [[-1.0 if c[0] == k else 0 for c in cols] for k in range(len(neg))]
    Aub += [[(1.0 if c[1] == p == c[2] else 0.5 * ((c[1] == p) + (c[2] == p))) for c in cols] for p in range(len(pos))]
    bub = [-float(cn) for _, cn in neg] + [float(cu) for _, cu in pos]
    r = linprog(np.zeros(len(cols)), A_ub=Aub, b_ub=bub, bounds=[(0, None)] * len(cols))
    if r.status != 0:
        return False, 'no AM-GM pairing found'
    mono = lambda e: sp.Mul(*[x ** int(k) for x, k in zip(syms, e)])
    rest = H.as_expr()
    used = []
    for (k, a, b), t in zip(cols, r.x):
        t = sp.nsimplify(round(t, 9))
        if t:
            mu, mw, mv = mono(pos[a][0]), mono(pos[b][0]), mono(neg[k][0])
            rest -= t * (mu + mw - 2 * mv) / 2
            used.append((t, mu, mw, mv))
    rest = sp.Poly(sp.expand(rest), *syms)
    ok = all(c >= 0 for _, c in rest.terms()) and len(rest.terms()) > 0
    return ok, f'{len(neg)} negative monomials dominated by AM-GM pairs; remainder has {len(rest.terms())} monomials, all positive'


if __name__ == '__main__' and '--prove' in sys.argv:
    print('\nNo-Hopf proofs for the squares without a certificate:')
    pats = {}
    for ts in itertools.product(TYPES, repeat=len(EDGES)):
        A = matrix(ts); pats.setdefault(canon(A), A)
    for c, A in pats.items():
        if never(A) or c in CERTS or not all(never(sub(A, S)) for S in itertools.combinations(range(N), 3)):
            continue
        ok, why = prove_no_hopf(A)
        print(f'  {desc(A):55s} | {"PROVED no Hopf point" if ok else "not proved"}: {why}')
