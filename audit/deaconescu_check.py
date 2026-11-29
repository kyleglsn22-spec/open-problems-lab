#!/usr/bin/env python3
"""Independent check for DC-1 (Deaconescu's conjecture, arXiv 2602.19340).

Brute force over G = S5 x C6^3 (25920 elements): count elements of exact order 6 using
order(a, c) = lcm(order(a), order(c)). Also lists the order distribution of S5 and of A5.
"""
from itertools import permutations, product
from math import gcd
from collections import Counter

def perm_order(p):
    seen, o = set(), 1
    for i in range(len(p)):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j); j = p[j]; L += 1
        o = o * L // gcd(o, L)
    return o

def sign(p):
    s, p = 1, list(p)
    for i in range(len(p)):
        while p[i] != i:
            j = p[i]; p[i], p[j] = p[j], p[i]; s = -s
    return s

def zorder(x, n=6):
    return n // gcd(x, n)

def lcm(a, b):
    return a * b // gcd(a, b)

S5 = list(permutations(range(5)))
ordS5 = Counter(perm_order(p) for p in S5)
ordA5 = Counter(perm_order(p) for p in S5 if sign(p) == 1)
print("S5 orders:", dict(sorted(ordS5.items())), " A5 orders:", dict(sorted(ordA5.items())))
assert sum(v for k, v in ordS5.items() if 6 % k == 0) == 66

C = list(product(range(6), repeat=3))
ordC = Counter(lcm(lcm(zorder(a), zorder(b)), zorder(c)) for a, b, c in C)
count = 0
for p in S5:
    op = perm_order(p)
    for c, m in ordC.items():
        if lcm(op, c) == 6:
            count += m
total = len(S5) * len(C)
print(f"|G| = {total}, elements of order 6: {count}, 2*count - |G| = {2*count - total}")
assert total == 25920 and count == 13482 and 2 * count >= total
print("ALL CHECKS PASS")
