---
problem: Fasi–Higham positivity conjecture — for odd m, all Taylor coefficients of 1/q_{k,m}(z) (q_{k,m} = denominator of the [k/m] Padé approximant to exp) are positive
source: https://arxiv.org/abs/2610.39051 (F. Scardino, "On a positivity conjecture of Fasi and Higham for Padé approximants to the matrix exponential", v1, Oct 2026, Thm 8.5; conjecture: M. Fasi, N. J. Higham, SIAM J. Matrix Anal. Appl. 40 (2019), Conjecture 3.2)
lean_statement: Lab/FasiHigham/Main.lean (all definitions stated by us)
status: disproved (formalized); diagonal case k = m open
---

# Fasi–Higham positivity conjecture (Padé approximants to exp)

## Statement
`q_{k,m}(z) = ∑_{j=0}^m (-1)^j C(m,j) (k+m-j)!/(k+m)! z^j` is the denominator of the `[k/m]` Padé approximant to
`e^z` (normalized `q(0) = 1`). Write `1/q_{k,m}(z) = ∑ c_n(k,m) z^n`. Fasi and Higham conjectured `c_n(k,m) > 0`
for every `k ≥ 0`, every odd `m ≥ 1` and every `n`. If true for `k = m` it would make one of their matrix-exponential
error bounds cost `O(d²)` instead of `O(d³)` flops.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| True for `k = 0` (every odd `m`) | 2610.39051, Thm 3.1 | No |
| Eventually positive (`c_n > 0` for `n ≥ N₀(k,m)`) whenever the positive zero of `q_{k,m}` is the unique zero of least modulus; this holds for each odd `m ≥ 3` and all large `k` | 2610.39051, Thms 7.1, 8.2 | No |
| False: `c₃₈(66,5) < 0`, `c₃₇(44,7) < 0`, `c₄₂(45,9) < 0` (exact rational arithmetic) | 2610.39051, Thm 8.5 | Yes (FH-1) |
| Infinitely many `(k, n)` with `c_n(k,5) < 0` (Hermite scaling limit) | 2610.39051, Cor. 9.2 | No |
| Diagonal case `k = m` | open (2610.39051, Sec. 10) | scan below |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| FH-1 | Lean: the Fasi–Higham conjecture is false. `coeff n (q_{k,m})⁻¹` in `ℚ⟦X⟧` equals the recurrence value `recip (padeCoeff k m) n` for all `k, m, n`, and the kernel evaluates `c₃₈(66,5)`, `c₃₇(44,7)`, `c₄₂(45,9)` and `c₄₁(42,9)` exactly as negative rationals | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_fasiHighamConjecture`, `coeff_inv_padeDen`, `c38_66_5`, `c37_44_7`, `c42_45_9`, `c41_42_9` in `Lab/FasiHigham/Main.lean`; independent check `audit/fasi_higham_check.py` (Newton inversion + `q·c = 1` check) |
| FH-2 | Smallest `k` with a negative coefficient (searching `n ≤ 10(k+m)+200`): `m = 3` none for `k ≤ 120`; `m = 5`: `k = 66` (`n = 38`); `m = 7`: `k = 44` (`n = 37`); `m = 9`: `k = 42` (`n = 41`, smaller than the paper's `(45, 9)`); `m = 11`: `k = 43` (`n = 46`) | Kyle + Claude, 2026-11-29 | numerical scan (exact rationals), not a proof of minimality for larger `n` | `explorer/fasi-higham/scan.py mink`; `c41_42_9` is Lean-checked |

Statement notes for the Auditor:
- `padeDen k m : Polynomial ℚ` is formula (1.1) of 2610.39051 written as `∑_{j<m+1} C((-1)^j ω_{k,m}(j)) X^j` with
  `ω_{k,m}(j) = C(m,j)·(k+m-j)!/(k+m)!` (natural subtraction is harmless since `j ≤ m`). The Taylor expansion of
  `1/q` at `0` is the inverse in `ℚ⟦X⟧` (`q` has constant term `1`, so `(q : ℚ⟦X⟧)⁻¹` is the true inverse; see
  `inv_mk_eq`, which proves `mk a * mk (recip a) = 1`).
- The conjecture is stated for all `k : ℕ` and odd `m` (`m ≥ 1` follows from oddness). Coefficients are rationals; the
  real/complex Taylor coefficients are the same numbers.
- The four sign checks are `decide +kernel` on `Rat` comparisons (no `native_decide`). Whole file builds in ~8 s.

## Log
- 2026-11-29: FH-1 Lean proof, audit script, scan script (`explorer/fasi-higham/scan.py`, exact rationals). Diagonal
  scan `k = m`, `n ≤ 60m + 200`: see `explorer/fasi-higham/logs/`. A 60-digit decimal version gave spurious
  "uncertain" results near `n = 100` for `m ≥ 51` (heavy cancellation, coefficients shrink ~100x per step), so the
  script now uses exact rationals only.

## Dead ends
- Fixed-precision decimal scan with a rigorous running error bound: the bound loses ~0.8 digits per step, useless
  beyond a few hundred terms.
