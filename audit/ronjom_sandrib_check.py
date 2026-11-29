#!/usr/bin/env python3
"""Independent check for RS-2 (Rønjom–Sandrib Galois-ring lifting conjecture; Bartoli–Stănică
arXiv 2608.30808).

Arithmetic in (Z/2^k)[X]/(X^5 + X^2 + 1) by naive polynomial multiplication and long division
(no closed-form reduction formula). Checks, for F = X + X^2 + X^3 + X^9 + X^10 + X^18 + X^24:
  * F permutes GR(2^k, 5) for k = 1 (the field F_32), 2 (GR(4,5), the Lean case) and 3;
  * its reduction f is APN on F_32 (every derivative equation has at most 2 solutions);
  * X^5 + X^2 + 1 is irreducible over F_2 (no factor of degree 1 or 2);
  * f(x) = (x + x^8 + x^16)^3 on F_32 and f'(x) = 1 + x^2 + x^8 has no zero.
"""
from itertools import product

MOD = [1, 0, 1, 0, 0, 1]  # 1 + X^2 + X^5, low degree first

def polymulmod(a, b, n):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    for d in range(len(c) - 1, 4, -1):  # long division by the monic modulus
        t = c[d]
        if t:
            for e, m in enumerate(MOD):
                c[d - 5 + e] -= t * m
    return tuple(x % n for x in c[:5])

def power(a, e, n):
    r = (1, 0, 0, 0, 0)
    for _ in range(e):
        r = polymulmod(r, a, n)
    return r

def add(a, b, n):
    return tuple((x + y) % n for x, y in zip(a, b))

def sub(a, b, n):
    return tuple((x - y) % n for x, y in zip(a, b))

EXPS = [1, 2, 3, 9, 10, 18, 24]

def F(a, n):
    r = (0,) * 5
    for e in EXPS:
        r = add(r, power(a, e, n), n)
    return r

for k in (1, 2, 3):
    n = 2 ** k
    elems = list(product(range(n), repeat=5))
    image = {F(a, n) for a in elems}
    print(f"GR({n},5): {len(elems)} elements, image size {len(image)}, permutation: {len(image) == len(elems)}")

F32 = list(product(range(2), repeat=5))
f = {a: F(a, 2) for a in F32}
worst = 0
for a in F32:
    if a == (0,) * 5:
        continue
    counts = {}
    for x in F32:
        b = sub(f[add(x, a, 2)], f[x], 2)
        counts[b] = counts.get(b, 0) + 1
    worst = max(worst, max(counts.values()))
print("differential uniformity of f on F_32:", worst, "(APN iff 2)")

# irreducibility of X^5+X^2+1 over F_2: no roots, no monic quadratic factor
def polymod2(p, q):
    p = p[:]
    while len(p) >= len(q):
        if p[-1]:
            s = len(p) - len(q)
            for i, c in enumerate(q):
                p[s + i] ^= c
        p.pop()
    return p
quads = [[c0, c1, 1] for c0 in (0, 1) for c1 in (0, 1)]
lin = [[c0, 1] for c0 in (0, 1)]
print("X^5+X^2+1 irreducible over F_2:", all(any(polymod2(MOD[:], q)) for q in lin + quads))

L = lambda x: add(add(x, power(x, 8, 2), 2), power(x, 16, 2), 2)
print("f = (x + x^8 + x^16)^3 on F_32:", all(f[x] == power(L(x), 3, 2) for x in F32))
deriv = lambda x: add(add((1, 0, 0, 0, 0), power(x, 2, 2), 2), power(x, 8, 2), 2)
print("f' = 1 + x^2 + x^8 has no zero on F_32:", all(deriv(x) != (0,) * 5 for x in F32))
