"""Focus (Lyapunov) quantities of planar cubic Kolmogorov systems at a Hopf point.

System, equilibrium moved to (1,1) (u = x-1, v = y-1):
    x' = x P(x,y),  y' = y Q(x,y),
    P = a1 u + a2 v + a3 u^2 + a4 u v + a5 v^2
    Q = b1 u - a1 v + b3 u^2 + b4 u v + b5 v^2,   b1 = -(1 + a1^2)/a2
so the Jacobian at (1,1) has trace 0 and determinant 1 (eigenvalues +-i).
Parameters p = (a1, a2, a3, a4, a5, b3, b4, b5); a2 != 0.

Method: complex coordinate z with z' = i z + F(z, zb); find H = z zb + ... with
dH/dt = sum_k L_k (z zb)^(k+1).  L_k is the k-th focus quantity (up to a positive
factor once L_1..L_{k-1} vanish).  Ring-generic: works with complex, mpmath mpc,
or any field class supporting + - * / and a conj() helper passed in.
"""
from __future__ import annotations


def vector_field(p, I, conj):
    a1, a2, a3, a4, a5, b3, b4, b5 = p
    b1 = -(1 + a1 * a1) / a2
    half = 1 / (2 * (I / I))  # ring one/2
    # u = cu z + conj(cu) zb, v = cv z + conj(cv) zb
    cu = half + a1 / (2 * I)
    cv = b1 / (2 * I)
    U = {(1, 0): cu, (0, 1): conj(cu)}
    V = {(1, 0): cv, (0, 1): conj(cv)}
    one = I / I
    UU, UV, VV = mul(U, U), mul(U, V), mul(V, V)
    P = add(add(scale(U, a1), scale(V, a2)), add(add(scale(UU, a3), scale(UV, a4)), scale(VV, a5)))
    Q = add(add(scale(U, b1), scale(V, -a1)), add(add(scale(UU, b3), scale(UV, b4)), scale(VV, b5)))
    up = mul(add({(0, 0): one}, U), P)   # u' = (1+u) P
    vp = mul(add({(0, 0): one}, V), Q)
    zp = add(up, scale(vp, (I - a1) / b1))   # z' = u' + (i - a1)/b1 v'
    return zp


def add(A, B):
    C = dict(A)
    for k, c in B.items():
        C[k] = C[k] + c if k in C else c
    return C


def scale(A, s):
    return {k: c * s for k, c in A.items()}


def mul(A, B):
    C = {}
    for (i, j), a in A.items():
        for (k, l), b in B.items():
            key = (i + k, j + l)
            C[key] = C[key] + a * b if key in C else a * b
    return C


def focus_quantities(p, N, I=1j, conj=lambda c: c.conjugate(), re=lambda c: c.real):
    """Return [L_1, ..., L_N]."""
    zp = vector_field(p, I, conj)
    zero = 0 * I
    F = {k: c for k, c in zp.items() if k[0] + k[1] >= 2}   # nonlinear part (degree 2, 3)
    Fb = {(k, j): conj(c) for (j, k), c in F.items()}
    H = {(1, 1): I / I}
    Ls = []
    for m in range(3, 2 * N + 3):
        # R = degree-m part of sum_{deg<m} h_{jk} (j z^{j-1} zb^k F + k z^j zb^{k-1} Fb)
        R = {}
        for (j, k), h in H.items():
            d = j + k
            for (a, b), f in F.items():
                if d - 1 + a + b != m:
                    continue
                if j:
                    key = (j - 1 + a, k + b)
                    R[key] = R.get(key, zero) + h * j * f
            for (a, b), f in Fb.items():
                if d - 1 + a + b != m:
                    continue
                if k:
                    key = (j + a, k - 1 + b)
                    R[key] = R.get(key, zero) + h * k * f
        for (j, k), r in R.items():
            if j == k:
                Ls.append(re(r))
            else:
                H[(j, k)] = -r / (I * (j - k))
    return Ls[:N]


if __name__ == "__main__":
    import random
    p = [random.uniform(-1, 1) for _ in range(8)]
    print(focus_quantities(p, 4))
