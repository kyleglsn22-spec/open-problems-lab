---
problem: Becker's conjecture — a rational composition S_d(X) S_d(Y) = z_1^d + ... + z_n^d of size [r, s, n] with d > 2 and char F ∤ d! forces n ≥ rs
source: https://arxiv.org/abs/2611.11750 (H.-L. Huang, Y. Liu, H. Lu, Y. Tang, "Becker's Conjecture on Compositions of Higher Degree Diagonal Forms", v1, Nov 2026, Thm 3.2; conjecture as recorded in D. B. Shapiro, Compositions of Quadratic Forms, de Gruyter 2000)
lean_statement: Lab/Becker/Main.lean (all definitions stated by us)
status: disproved as stated (formalized); true for polynomial compositions over formally real fields in even degree (2611.11750, not formalized)
---

# Becker's conjecture on compositions of diagonal forms

## Statement
For a field `F`, `d ≥ 2` and `S_d(X) = x_1^d + ⋯ + x_r^d`, a rational composition of size `[r, s, n]` is an identity
`S_d(X) S_d(Y) = ∑_{ν=1}^{n} z_ν^d` with nonzero `z_ν ∈ F(X, Y)`. The products `x_i y_j` give one with `n = rs`.
Becker's conjecture (Shapiro's formulation): if `d > 2` and `char F ∤ d!`, then `n ≥ rs`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False in every odd degree over every characteristic-0 field: size `[r, s, 2^{d−1}]` from the finite-difference identity | 2611.11750, Thm 3.2 | Yes for `d = 3`, `F = ℚ`, `r = s = 3` (BK-1) |
| False in every degree over a finite extension of `ℚ`: size `[r, s, d]` | 2611.11750, Thm 3.1 | No |
| True (`n ≥ rs`) for polynomial compositions over formally real fields in even degree `d ≥ 4` | 2611.11750 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| BK-1 | Lean: `BeckerConjecture` is false. Over `ℚ`, with `P = S₃(X) S₃(Y)/6` (3 + 3 variables), `(P−1)³ + (P+1)³ + (−P)³ + (−P)³ = S₃(X) S₃(Y)`, and the four summands are nonzero (value at the all-ones point is `1/2, 5/2, −3/2, −3/2`), so a composition of size `[3, 3, 4]` exists with `4 < 9` | Kyle + Claude, 2026-11-29 | proved, internal audit pass (2026-11-29) | `not_beckerConjecture`, `sum_zp`, `zp_ne_zero` in `Lab/Becker/Main.lean`; independent check `audit/becker_check.py` |

Statement notes for the Auditor:
- `F(X, Y)` is `FractionRing (MvPolynomial (Fin r ⊕ Fin s) F)`; `S_d(X) S_d(Y)` is mapped into it with `algebraMap`.
- `char F ∤ d!` is `¬ (ringChar F ∣ d.factorial)`; for `ℚ`, `ringChar = 0` and `0 ∣ 6` is false.
- Disclosure: the counterexample is elementary (the paper itself calls it a failure of "this formulation"). The
  intended spirit of Becker's question (formally real fields, or integer coefficients as in Nathanson's question) is
  not touched: over `ℝ` in odd degree the identity above still works, but in even degree the paper proves the bound
  for polynomial summands. Rational (non-polynomial) summands over formally real fields in even degree, and
  Nathanson's integer-coefficient version, stay open.
