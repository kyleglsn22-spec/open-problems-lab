#!/usr/bin/env python3
"""Independent check for ES-1 (Tucker-Zhu counterexample to Jones-Levy Conjecture 1.2(1)).

phi(z) = z^6, alpha = -1 over Q. Checks, with exact integer polynomial arithmetic, that
z^(6^n) + 1 = prod_{j=0..n} Phi_{2^(n+1) 3^j}(z) for n = 1, 2, 3 (cyclotomic polynomials are
irreducible over Q, so the factor count is n + 1), and that -1 is not periodic.
"""


def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def divexact(a, b):
    a = a[:]
    q = [0] * (len(a) - len(b) + 1)
    for i in range(len(q) - 1, -1, -1):
        c = a[i + len(b) - 1] // b[-1]
        q[i] = c
        for j, y in enumerate(b):
            a[i + j] -= c * y
    assert not any(a), "not exact"
    return q


cyc = {}


def phi(m):
    if m not in cyc:
        p = [-1] + [0] * (m - 1) + [1]  # z^m - 1
        for d in range(1, m):
            if m % d == 0:
                p = divexact(p, phi(d))
        cyc[m] = p
    return cyc[m]


for n in (1, 2, 3):
    N = 6 ** n
    lhs = [1] + [0] * (N - 1) + [1]
    rhs = [1]
    for j in range(n + 1):
        rhs = mul(rhs, phi(2 ** (n + 1) * 3 ** j))
    assert lhs == rhs, n
    print(f"n={n}: z^{N}+1 = product of {n + 1} cyclotomic polynomials")

orbit = [-1]
for _ in range(5):
    orbit.append(orbit[-1] ** 6)
assert all(x != -1 for x in orbit[1:])
print("orbit of -1:", orbit, "(never returns to -1)")
