"""Numerical companion to ledger/lv3-balanced-no-cycles.md (LV3-B1).

Theorem LV3-B1 says: a 3-species Lotka-Volterra community whose interaction signs are *balanced*
(all mutualists, or all mutualists after re-labelling some species as 'the other side', patterns
tri01 and tri09) and whose species are all self-limited has NO periodic orbit of any size,
for any growth rates.

The proof uses one identity.  In flipped log coordinates w_i = s_i * log x_i the model reads
w' = g(w) with g_i(w) = s_i * (r_i - sum_j A_ij x_j), and the vector field G = g x (1,1,1) has

    curl(G)_i = sum_{j != i} x_j * (A_jj - s_i s_j A_ij)                          (*)

which is > 0 for every i when the pattern is balanced (s_i s_j A_ij <= 0) and A_jj > 0.

This script checks, in order:
  1. (*) against centred finite differences for random balanced webs, and positivity of curl G.
  2. Control: for the certified tri03 order-7 web (which HAS limit cycles), no sign flip s makes
     the pattern balanced, and for every s, curl G has a negative component somewhere. So the
     argument correctly fails on a web known to cycle.
  3. Simulation of random tri01 / tri09 webs (random magnitudes, growth rates of both signs,
     interior equilibrium at (1,1,1)), forward and backward in time.  We count orbits that stay
     bounded and away from the boundary but do not settle to an equilibrium.  The theorem says
     this count must be 0.

Run:  python3 balanced_check.py            (about a minute)
"""
import itertools, json, sys
import numpy as np
from scipy.integrate import solve_ivp

VERSION = "balanced_check 1.0"
E3 = np.ones(3)


def balancing_signs(A):
    """Sign vectors s with s_i s_j A_ij <= 0 for all i != j (s and -s both listed)."""
    out = []
    for s in itertools.product([1, -1], repeat=3):
        if all(s[i] * s[j] * A[i][j] <= 0 for i in range(3) for j in range(3) if i != j):
            out.append(np.array(s))
    return out


def g_field(A, s):
    A = np.asarray(A, float)
    r = A @ E3                                   # equilibrium at (1,1,1)
    def g(w):
        x = np.exp(s * w)
        return s * (r - A @ x)
    return g


def curl_fd(A, s, w, h=1e-6):
    g = g_field(A, s)
    G = lambda v: np.cross(g(v), E3)
    D = np.array([(G(w + h * np.eye(3)[k]) - G(w - h * np.eye(3)[k])) / (2 * h) for k in range(3)]).T
    return np.array([D[2, 1] - D[1, 2], D[0, 2] - D[2, 0], D[1, 0] - D[0, 1]])


def curl_formula(A, s, w):
    A = np.asarray(A, float)
    x = np.exp(s * w)
    return np.array([sum(x[j] * (A[j, j] - s[i] * s[j] * A[i, j]) for j in range(3) if j != i)
                     for i in range(3)])


def random_balanced(rng, pattern):
    P = np.array(pattern, float)
    A = P * rng.exponential(1.0, (3, 3))
    for i in range(3):
        A[i, i] = rng.exponential(1.0) + 0.05
    return A


def check_identity(rng, n=3000):
    bad = 0
    for _ in range(n):
        pattern = PATTERNS[rng.integers(2)]
        A = random_balanced(rng, pattern)
        s = balancing_signs(A)[0]
        w = rng.normal(0, 1.5, 3)
        c1, c2 = curl_fd(A, s, w), curl_formula(A, s, w)
        if not np.allclose(c1, c2, rtol=1e-5, atol=1e-6) or (c2 <= 0).any():
            bad += 1
    return bad


def check_control(path):
    with open(path) as f:
        cert = json.load(f)
    A = np.array([[float(v) for v in row] for row in cert["A"]])
    if balancing_signs(A):
        return False
    rng = np.random.default_rng(7)
    for s in itertools.product([1, -1], repeat=3):
        s = np.array(s)
        found_neg = any((curl_formula(A, s, rng.normal(0, 2, 3)) < 0).any() for _ in range(2000))
        if not found_neg:
            return False
    return True


def classify(A, x0, direction, T=400.0):
    A = np.asarray(A, float)
    r = A @ E3
    def f(t, y):                                  # log coordinates y = log x
        return direction * (r - A @ np.exp(y))
    def big(t, y): return 6.0 - y.max()           # x > e^6 ~ 400: running off
    def small(t, y): return y.min() + 12.0        # x < e^-12: collapsing to the boundary
    big.terminal = small.terminal = True
    y = np.log(x0)
    for _ in range(3):                            # slow approach (eigenvalue near 0): extend 400 -> 4000 -> 40000
        sol = solve_ivp(f, (0, T), y, events=[big, small], rtol=1e-9, atol=1e-11, method="LSODA")
        if sol.status == 1:
            return "runs off" if len(sol.t_events[0]) else "to boundary"
        y = sol.y[:, -1]
        if np.abs(f(0, y)).max() < 1e-6:
            return "settles"
        T *= 10
    return "BOUNDED-NONCONVERGENT"


def check_simulation(rng, nwebs=150, starts=3):
    counts = {}
    for k in range(nwebs):
        A = random_balanced(rng, PATTERNS[k % 2])
        for _ in range(starts):
            x0 = np.exp(rng.normal(0, 0.8, 3))
            for d in (1, -1):
                c = classify(A, x0, d)
                counts[c] = counts.get(c, 0) + 1
    return counts


# tri09 (all mutualists) and tri01 (1,2 mutualists, both compete with 3), patterns.py convention
PATTERNS = [[[1, -1, -1], [-1, 1, -1], [-1, -1, 1]],
            [[1, -1, 1], [-1, 1, 1], [1, 1, 1]]]

if __name__ == "__main__":
    rng = np.random.default_rng(2026)
    print(VERSION)
    bad = check_identity(rng)
    print(f"1. curl identity + positivity: {bad} failures in 3000 random balanced webs")
    ctrl = check_control("certs/tri03_order7.json")
    print(f"2. control (tri03 order-7 web, known to cycle): argument fails as it should: {ctrl}")
    if bad or not ctrl:
        print("SELFTEST FAIL"); sys.exit(1)
    print("SELFTEST PASS (identity and control)")
    counts = check_simulation(rng)
    print("3. simulation outcomes (150 webs x 3 starts x forward/backward):", counts)
    print("   bounded non-convergent orbits:", counts.get("BOUNDED-NONCONVERGENT", 0))
