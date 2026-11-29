# Fasi–Higham positivity: scans

Background: [ledger/fasi-higham-pade.md](../../ledger/fasi-higham-pade.md). The conjecture (all Taylor coefficients of
`1/q_{k,m}` positive for odd `m`) is false (FH-1, Lean), but the **diagonal case `k = m`**, the one used in the
matrix-exponential algorithm, is open. `scan.py` checks coefficients with exact rationals.

- `python3 scan.py --selftest` (must print `SELFTEST PASS`).
- `python3 scan.py diag --mmin A --mmax B > logs/diag-A-B.json`: for each odd `m` in `[A, B]`, `k = m`, all
  `n ≤ 60m + 200`. A line with `"status": "negative"` (or `"zero"`) would disprove the diagonal case: post it in the
  issue at once.
- `python3 scan.py mink --mmin A --mmax B --kmax K --nfactor 10 > logs/mink-A-B.json`: smallest `k ≤ K` with a
  negative coefficient (`n ≤ 10(k+m) + 200`), for each odd `m` in `[A, B]`.
- `--resume FILE` skips the `m` values already finished in FILE (write the new output to a new file).

Results so far: diagonal positive for every odd `m ≤ 49` (`logs/diag-3-49.json`). Smallest `k`: 66, 44, 42, 43, 44,
48, 50, 54, 57, 61, 65, 69 for `m = 5, 7, …, 27` (`logs/mink-*.json`), growing roughly like `1.6m + 22`, so the
diagonal `k = m` looks safe, but nobody has a proof.
