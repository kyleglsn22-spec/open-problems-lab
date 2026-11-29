"""Numerical (non-rigorous) illustration: unfold a certified order-k weak focus into k
nested limit cycles and find them by direct simulation of the 3-species ODE.

Usage: python3 confirm.py candidate.json amp1 amp2 ... (target amplitudes, relative)
"""
import sys, json, math
import numpy as np
import mpmath
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from focus import focus_quantities, char_coeffs, ComplexRing, MpRing

def mu_omega(A):
    ev = np.linalg.eigvals(-np.array(A, dtype=float))
    z = ev[np.argmax(ev.imag)]
    return z.real, z.imag

def design(A0, unknowns, k, rho, R):
    """Change the unknown entries so that mu/omega + L1 rho + ... = L_k prod(rho - rho_i)."""
    A0 = [[mpmath.mpf(x) for x in r] for r in A0]
    Lk = focus_quantities(A0, k, R)[k-1]
    poly = np.poly(rho)[::-1] * float(Lk)       # ascending coefficients, leading = Lk
    target = [mpmath.mpf(c) for c in poly[:k]]  # mu/omega, L1, ..., L(k-1)
    def F(*x):
        A = [r[:] for r in A0]
        for t, (i, j) in enumerate(unknowns):
            A[i][j] = x[t]
        T, S, D = char_coeffs(A)
        # mu/omega exactly from the cubic: eigenvalues of -A
        Am = mpmath.matrix(A)
        ev = mpmath.eig(-Am)[0]
        z = max(ev, key=lambda e: mpmath.im(e))
        Ls = focus_quantities(A, k - 1, R) if k > 1 else []
        return [mpmath.re(z) / mpmath.im(z) - target[0]] + [Ls[t] - target[t+1] for t in range(k - 1)]
    x0 = [A0[i][j] for (i, j) in unknowns]
    x = mpmath.findroot(F, x0, tol=mpmath.mpf(10)**-40)
    x = [x[t] for t in range(len(unknowns))]
    A = [r[:] for r in A0]
    for t, (i, j) in enumerate(unknowns):
        A[i][j] = x[t]
    return [[float(v) for v in r] for r in A]

def rhs(t, u, A):
    x = u
    return [-x[i] * sum(A[i][j] * (x[j] - 1) for j in range(3)) for i in range(3)]

def section_map(A, P):
    """Poincare map on the half-plane Im(y1) = 0, Re(y1) > 0, where y = P^-1 (x - 1)
    are eigen-coordinates (y1 rotates, y3 is the transverse direction).
    Returns (Re y1 after one turn) - (start), and the return time."""
    Pm = np.array(P, dtype=complex)
    W = np.linalg.inv(Pm)[0]          # y1 = W . (x - 1)
    one = np.ones(3)
    p1 = Pm[:, 0]
    def ev(t, u, *a):
        return float(np.imag(np.dot(W, u - one)))
    ev.direction = 1
    ev3 = np.linalg.eigvals(-np.array(A))
    Treal = -min(e.real for e in ev3)            # decay rate onto the centre manifold
    period = 2 * np.pi / max(e.imag for e in ev3)
    burn = 30.0 / Treal
    def ret(s):
        """Start at y1 = s on the linear eigenplane, let the orbit settle onto the
        centre manifold for two turns, then return (next crossing - this crossing)."""
        u0 = one + 2 * s * p1.real
        sol = solve_ivp(rhs, (0, burn + 3.5 * period), u0, args=(A,), method='DOP853', rtol=1e-13,
                        atol=1e-15, events=ev)
        cr = [float(np.dot(W, ue - one).real) for te, ue in zip(sol.t_events[0], sol.y_events[0])
              if te > burn and np.dot(W, ue - one).real > 0]
        if len(cr) < 2:
            return None, None
        return cr[1] - cr[0], cr[0]
    return ret

if __name__ == '__main__':
    c = json.load(open(sys.argv[1]))
    amps = [float(a) for a in sys.argv[2:]]
    k = c['order']
    R = MpRing(50)
    A0 = c['A']
    _, P = focus_quantities([[float(x) for x in r] for r in A0], 1, ComplexRing, return_P=True)
    p1 = np.array([P[r][0] for r in range(3)])
    rho_s = amps   # target |y1| (eigen-coordinates)
    rho = [r**2 for r in rho_s]
    A = design(A0, [tuple(u) for u in c['unknowns']], k, rho, R)
    print('designed A =', A)
    print('growth rates r =', [sum(r) for r in A], ' mu/omega =', mu_omega(A)[0] / mu_omega(A)[1])
    _, P = focus_quantities(A, 1, ComplexRing, return_P=True)
    ret = section_map(A, P)
    grid = np.linspace(0.5 * min(rho_s), 1.25 * max(rho_s), 36)
    vals = [ret(s)[0] for s in grid]
    print(' s, displacement after one turn:')
    for s, v in zip(grid, vals):
        print('  %.4f  %s' % (s, '%+.3e' % v if v is not None else 'None'))
    roots = []
    for (s0, v0), (s1, v1) in zip(zip(grid, vals), zip(grid[1:], vals[1:])):
        if v0 is not None and v1 is not None and v0 * v1 < 0:
            r = brentq(lambda s: ret(s)[0], s0, s1, xtol=1e-12)
            st = 'attracting' if v0 > 0 else 'repelling'
            roots.append((ret(r)[1], st))
    print('LIMIT CYCLES FOUND:', len(roots))
    for r in roots:
        print('  cycle crosses the section at y1 = %.5f  (%s)' % r)
