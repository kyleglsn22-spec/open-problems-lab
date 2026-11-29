#!/usr/bin/env python3
"""Fasi–Higham positivity: scan Taylor coefficients of 1/q_{k,m}(z) for sign changes.

q_{k,m}(z) = sum_{j=0}^m (-1)^j w_j z^j with w_j = C(m,j) (k+m-j)!/(k+m)!  (Padé denominator for exp).
c_0 = 1, c_n = sum_{j=1}^{min(m,n)} (-1)^(j+1) w_j c_{n-j}.
Fasi and Higham (2019) conjectured c_n > 0 for every odd m. Scardino (arXiv:2610.39051) disproved it with
k much larger than m; the DIAGONAL case k = m (the one that matters for the matrix exponential) is OPEN.

Arithmetic: exact rationals (fractions.Fraction), so every line is a proof for its range of n.
(Fixed-precision decimals are NOT safe here: the coefficients shrink by ~100x per step for k = m ~ 50
and the recurrence cancels heavily; a 60-digit run reports spurious trouble near n = 100.)

Modes
  diag:  for every odd m in [mmin, mmax], k = m, check n = 0..nfactor*m + 200.
  mink:  for every odd m in [mmin, mmax], the smallest k <= kmax with a negative c_n,
         n <= nfactor*(k+m) + 200.
Usage
  python3 scan.py --selftest
  python3 scan.py diag --mmin 3 --mmax 101 > logs/diag-3-101.json
  python3 scan.py mink --mmin 5 --mmax 21 --kmax 200 > logs/mink-5-21.json
  python3 scan.py --exact-check 66 5 38
Resumable: each (k, m) is printed as one JSON line as soon as it finishes; pass --resume FILE to skip
the (k, m) pairs already in FILE.
"""
import argparse, json, sys, time
from fractions import Fraction
from math import comb, factorial

VERSION = "fasi-higham-scan 1.1"


def weights(k, m):
    return [Fraction(comb(m, j) * factorial(k + m - j), factorial(k + m)) for j in range(m + 1)]


def exact_coeffs(k, m, N):
    w = weights(k, m)
    c = [Fraction(1)]
    for n in range(1, N + 1):
        c.append(sum((-1) ** (j + 1) * w[j] * c[n - j] for j in range(1, min(m, n) + 1)))
    return c


def scan_pair(k, m, N, prec=None):
    """Exact (fractions). Return ('positive', N) if c_n > 0 for all n <= N, else ('negative', n) or
    ('zero', n) for the first n with c_n <= 0."""
    w = weights(k, m)
    sw = [w[j] if j % 2 == 1 else -w[j] for j in range(m + 1)]
    c = [Fraction(1)]
    for n in range(1, N + 1):
        v = sum(sw[j] * c[n - j] for j in range(1, min(m, n) + 1))
        if v <= 0:
            return ("negative" if v < 0 else "zero"), n
        c.append(v)
    return "positive", N


def selftest():
    # Known: m=5 first negative at k=66, n=38; m=7 at k=44, n=37; m=3 none up to k=60.
    st, n = scan_pair(66, 5, 400)
    assert (st, n) == ("negative", 38), (st, n)
    st, n = scan_pair(65, 5, 1000)
    assert st == "positive", (st, n)
    st, n = scan_pair(44, 7, 400)
    assert (st, n) == ("negative", 37), (st, n)
    ex = exact_coeffs(66, 5, 38)
    assert ex[38] < 0 and all(x > 0 for x in ex[:38])
    print(f"SELFTEST PASS {VERSION}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", nargs="?", choices=["diag", "mink"])
    ap.add_argument("--mmin", type=int, default=3)
    ap.add_argument("--mmax", type=int, default=3)
    ap.add_argument("--kmax", type=int, default=200)
    ap.add_argument("--nfactor", type=int, default=60)
    ap.add_argument("--resume", type=str, default=None)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--exact-check", nargs=3, type=int, metavar=("K", "M", "N"))
    a = ap.parse_args()
    if a.selftest:
        selftest()
        return
    if a.exact_check:
        k, m, n = a.exact_check
        c = exact_coeffs(k, m, n)
        print(json.dumps({"version": VERSION, "k": k, "m": m, "n": n, "negative": c[n] < 0,
                          "value_float": float(c[n]), "value": str(c[n])}))
        return
    done = set()
    if a.resume:
        for line in open(a.resume):
            try:
                r = json.loads(line)
                if "m" in r and "k" in r:
                    done.add((r["mode"], r["m"], r.get("kfirst", r["k"])))
            except Exception:
                pass
    print(json.dumps({"version": VERSION, "mode": a.mode, "mmin": a.mmin, "mmax": a.mmax, "kmax": a.kmax,
                      "nfactor": a.nfactor}), flush=True)
    for m in range(a.mmin | 1, a.mmax + 1, 2):
        t0 = time.time()
        if a.mode == "diag":
            if ("diag", m, m) in done:
                continue
            N = a.nfactor * m + 200
            st, n = scan_pair(m, m, N)
            print(json.dumps({"mode": "diag", "m": m, "k": m, "N": N, "status": st, "index": n,
                              "seconds": round(time.time() - t0, 2)}), flush=True)
            if st != "positive":
                print(f"# {st.upper()} at m={m}, n={n}: post this in the issue", file=sys.stderr)
        else:
            if ("mink", m, 0) in done:
                continue
            res = {"mode": "mink", "m": m, "k": None, "kfirst": 0, "status": "none_up_to_kmax"}
            for k in range(0, a.kmax + 1):
                st, n = scan_pair(k, m, a.nfactor * (k + m) + 200)
                if st != "positive":
                    res.update({"k": k, "index": n, "status": st})
                    break
            res["seconds"] = round(time.time() - t0, 2)
            print(json.dumps(res), flush=True)


if __name__ == "__main__":
    main()
