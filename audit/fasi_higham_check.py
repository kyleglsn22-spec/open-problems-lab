#!/usr/bin/env python3
"""Independent check for FH-1 (Fasi–Higham positivity conjecture, Scardino arXiv:2610.39051).

Recomputes the Taylor coefficients c_n(k, m) of 1/q_{k,m}(z) WITHOUT the recurrence used in the
Lean file: it builds q_{k,m} straight from the Padé formula (1.1),
    q_{k,m}(z) = sum_{j=0}^m (-1)^j C(m,j) (k+m-j)!/(k+m)! z^j,
inverts it as a truncated power series by Newton iteration (c <- c (2 - q c) mod z^N), and then
checks directly that q * c = 1 + O(z^N). It prints the signs of the three coefficients from
Scardino's Theorem 8.5 and of c_41(42, 9) (an extra counterexample with smaller k, found by us).
Exact rational arithmetic only (fractions.Fraction).
"""
from fractions import Fraction
from math import comb, factorial


def q_coeffs(k, m):
    return [Fraction((-1) ** j * comb(m, j) * factorial(k + m - j), factorial(k + m)) for j in range(m + 1)]


def mul_trunc(a, b, N):
    out = [Fraction(0)] * N
    for i, x in enumerate(a[:N]):
        if x:
            for j, y in enumerate(b[: N - i]):
                out[i + j] += x * y
    return out


def inverse(q, N):
    c = [Fraction(1)]  # q[0] = 1
    prec = 1
    while prec < N:
        prec = min(2 * prec, N)
        qc = mul_trunc(q, c, prec)
        two_minus = [-x for x in qc]
        two_minus[0] += 2
        c = mul_trunc(c, two_minus, prec)
    return c


def main():
    ok = True
    for k, m, n in [(66, 5, 38), (44, 7, 37), (45, 9, 42), (42, 9, 41)]:
        q = q_coeffs(k, m)
        assert q[0] == 1
        c = inverse(q, n + 1)
        prod = mul_trunc(q, c, n + 1)
        assert prod[0] == 1 and all(x == 0 for x in prod[1:]), "q*c != 1"
        neg = c[n] < 0
        firstneg = min(i for i, x in enumerate(c) if x <= 0)
        print(f"c_{n}({k},{m}) = {float(c[n]):.6e}  negative={neg}  first non-positive index={firstneg}")
        ok &= neg
    print("ALL CHECKS PASS" if ok else "CHECK FAILED")


if __name__ == "__main__":
    main()
