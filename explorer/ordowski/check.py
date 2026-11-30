#!/usr/bin/env python3
"""Independent check for OR-1: 275105655 refutes Ordowski's conjecture (OEIS A371303).

S = {k > 2 : k - 2^(2^m) and k + 2^(2^m) prime for every m >= 0 with 2^(2^m) < k}.
Ordowski conjectured S = {9, 15, 195}. Trial division only.
"""


def isprime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def in_s(k):
    m = 0
    while 2 ** (2 ** m) < k:
        d = 2 ** (2 ** m)
        if not (isprime(k - d) and isprime(k + d)):
            return False
        m += 1
    return k > 2


assert all(in_s(k) for k in (9, 15, 195))
assert [k for k in range(3, 5000) if in_s(k)] == [9, 15, 195]
k = 275105655
assert in_s(k)
print(f"{k} is in S (pairs for m = 0..4 all prime); S restricted to k < 5000 is [9, 15, 195]")
