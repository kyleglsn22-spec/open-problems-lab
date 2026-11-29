"""tri15 (predation loop) centre mechanisms, numerical companion to ledger/lv3-tri15-ceiling.md.

1. Builds random tri15 webs with EQUAL growth rates at a Hopf point and prints L1..L4 (all ~0: a centre).
2. Builds random tri15 webs whose three carrying capacities K_i = r_i/A_ii span an INVARIANT PLANE
   sum x_i/K_i = 1 through the coexistence point, at a Hopf point, and prints L1..L4 (all ~0).
3. Takes the centre points found by driving L3 -> 0 from order-3 search records (food-web thread),
   and reports which mechanism each one satisfies.

    python3 tri15_centres.py        (a few minutes, mpmath)
"""
import sys, json, random
import mpmath
from focus import focus_quantities, MpRing, char_coeffs

mpmath.mp.dps = 50
R = MpRing(50)
S15 = [[1, -1, 1], [1, 1, -1], [-1, 1, 1]]


def Ls(A, m=4):
    return [mpmath.re(x) for x in focus_quantities(A, m, R)]


def plane_defects(A):
    """Max defect of the invariant-plane conditions for 1 - sum x_i/K_i = 0, and of p=(1,1,1) on it."""
    r = [sum(row) for row in A]
    c = [-A[i][i] / r[i] for i in range(3)]
    d = max(abs(-(c[i] * A[i][j] + c[j] * A[j][i]) - c[i] * c[j] * (r[i] + r[j]))
            for i in range(3) for j in range(i + 1, 3))
    return d, abs(1 + sum(c))


def equal_r_defect(A):
    r = [sum(row) for row in A]
    return max(abs(r[i] - r[0]) for i in range(3)) / max(abs(x) for x in r)


def sample(kind, rng, n=3):
    out = []
    while len(out) < n:
        v = {(i, j): mpmath.mpf(10) ** rng.uniform(-1, 1) for i in range(3) for j in range(3)}
        if kind == 'equal':
            free = [(1, 1), (2, 2), (0, 2)]
        else:
            free = [(0, 1), (1, 2), (2, 0), (1, 1)]

        def mk(*z):
            A = [[S15[i][j] * v[(i, j)] for j in range(3)] for i in range(3)]
            A[0][0] = mpmath.mpf(1)
            for (i, j), x in zip(free, z):
                A[i][j] = S15[i][j] * x if i != j else x
            return A

        def F(*z):
            A = mk(*z)
            T, S, D = char_coeffs(A)
            r = [sum(row) for row in A]
            if kind == 'equal':
                return [r[1] - r[0], r[2] - r[0], D - S * T]
            c = [-A[i][i] / r[i] for i in range(3)]
            eqs = [-(c[i] * A[i][j] + c[j] * A[j][i]) - c[i] * c[j] * (r[i] + r[j])
                   for i in range(3) for j in range(i + 1, 3)]
            return eqs + [D - S * T]
        try:
            z = mpmath.findroot(F, [v[f] for f in free])
        except Exception:
            continue
        A = mk(*z)
        if any(A[i][j] * S15[i][j] <= 0 for i in range(3) for j in range(3)):
            continue
        if char_coeffs(A)[1] <= 0:
            continue
        out.append(A)
    return out


if __name__ == '__main__':
    rng = random.Random(15)
    for kind in ('equal', 'plane'):
        for A in sample(kind, rng):
            L = Ls(A)
            print(f'{kind:5s} family: L1..L4 =', [mpmath.nstr(x, 3) for x in L],
                  ' plane defect', mpmath.nstr(plane_defects(A)[0], 3), ' p-on-plane', mpmath.nstr(plane_defects(A)[1], 3))
    try:
        pts = json.load(open(sys.argv[1])) if len(sys.argv) > 1 else []
    except FileNotFoundError:
        pts = []
    for A in pts:
        A = [[mpmath.mpf(x) for x in row] for row in A]
        print('search centre point: equal-r defect', mpmath.nstr(equal_r_defect(A), 3),
              ' plane defect', mpmath.nstr(plane_defects(A)[0], 3))
