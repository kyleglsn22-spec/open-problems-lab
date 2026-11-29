#!/usr/bin/env python3
"""Independent check of SOL-1: Solubilizer Conjecture A.1 (arXiv:2412.16177v1) fails in A5.

Computes Sol(x) = {y : <x, y> soluble} in A5 for the 5-cycle x and for y = x^2 by brute force
(closure, then derived series), checks that A5 is simple and non-soluble, and that the
intersection Sol(x) ∩ Sol(x^2) is non-empty but contains no non-trivial normal subgroup.
"""
from itertools import permutations

e = tuple(range(5))


def mul(p, q):  # (p*q)(i) = p(q(i))
    return tuple(p[q[i]] for i in range(5))


def inv(p):
    r = [0] * 5
    for i, v in enumerate(p):
        r[v] = i
    return tuple(r)


def even(p):
    return sum(p[i] > p[j] for i in range(5) for j in range(i + 1, 5)) % 2 == 0


A5 = [p for p in permutations(range(5)) if even(p)]
assert len(A5) == 60


def closure(gens):
    H = {e}
    frontier = [e]
    while frontier:
        new = []
        for h in frontier:
            for s in gens:
                k = mul(h, s)
                if k not in H:
                    H.add(k)
                    new.append(k)
        frontier = new
    return H


def derived(H):
    return closure([mul(mul(a, b), mul(inv(a), inv(b))) for a in H for b in H])


def soluble(H):
    while len(H) > 1:
        D = derived(H)
        if len(D) == len(H):
            return False
        H = D
    return True


x = (1, 2, 3, 4, 0)
y = mul(x, x)
assert y == (2, 3, 4, 0, 1)
sol = lambda a: {b for b in A5 if soluble(closure([a, b]))}
S = sol(x) & sol(y)
print("|Sol(x)| =", len(sol(x)), " |Sol(x) ∩ Sol(x^2)| =", len(S))
assert len(S) == 10 and e in S
X = closure([x])
assert sol(x) == {g for g in A5 if {mul(mul(g, h), inv(g)) for h in X} == X}  # = N(<x>) = D10
assert not soluble(set(A5))
# simplicity: the normal closure of every non-identity element is A5
for a in A5:
    if a != e:
        conj = {mul(mul(g, a), inv(g)) for g in A5}
        assert len(closure(list(conj))) == 60
# so the only non-trivial normal subgroup is A5 itself, which is not inside S
assert not set(A5) <= S
g = (0, 2, 1, 4, 3)
assert g not in sol(x) and len(closure([x, g])) == 60
print("A5 simple and non-soluble; Sol(x) ∩ Sol(x^2) contains no non-trivial normal subgroup")
print("=> Conjecture A.1 is FALSE")
