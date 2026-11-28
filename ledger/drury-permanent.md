---
problem: Drury permanent conjecture, real case: for every real positive semidefinite n × n matrix A, (a_11 per B)^2 + (∑_{k≥2} a_1k^2 per B_{k-1,k-1})^2 ≤ (per A)^2, where B deletes row/column 1 of A and B_jj deletes row/column j of B
source: L. R. Chalmers, "A real counterexample to the Drury permanent conjecture", Electron. J. Linear Algebra 42 (2026) 730–734, Theorem 2.1; conjecture: F. Zhang, Spec. Matrices 4 (2016), Eq. (20) (attributed to Drury); real case asked by G. Hutchinson, Spec. Matrices 5 (2017) 301–302
lean_statement: Lab/DruryPermanent/Main.lean (all definitions stated by us; permanent is Mathlib's `Matrix.permanent`)
status: solved (formalized)
---

# Drury permanent conjecture (real case)

## Statement
Let `A = (a_ij)` be an `n × n` positive semidefinite Hermitian matrix, `B` the matrix obtained by
deleting the first row and column of `A`, and `B_jj` the matrix obtained from `B` by deleting its
`j`-th row and column. Drury's conjecture (published by Zhang 2016):
`(a_11 per B)^2 + (∑_{k=2}^n |a_1k|^2 per B_{k-1,k-1})^2 ≤ (per A)^2`.
It would imply the Chollet conjecture. Hutchinson disproved it over `ℂ` (4 × 4) and asked about
real matrices, where it would still imply the real Chollet conjecture.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| False over `ℂ`: a `4 × 4` complex correlation matrix | Hutchinson 2017 | No |
| Paksoy's real `5 × 5` example refutes a different inequality (order `n − 1` minors), not this one | Paksoy, ELA 39 (2023); Chalmers §3 | No |
| False over `ℝ`: `A = X Xᵀ`, `X` an `8 × 3` integer matrix, rank 3; LHS − RHS = 1 261 300 962 276 352 | Chalmers 2026, Theorem 2.1 | Yes (DR-1) |
| Counterexamples of every order `n ≥ 8` (direct sums with identity matrices) | Chalmers 2026, Theorem 2.1 | No (DR-1 uses order 8 only) |
| Minimal order of a real counterexample: at most 8, exact value open (deleting rows of the `X(a,b,c)` family gives no violation at orders 4–7) | Chalmers 2026, §4 | No |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| DR-1 | Lean: the real case of the Drury permanent conjecture is false. Chalmers' matrix `A = X Xᵀ` (order 8) is positive semidefinite, `per A = 1204741248`, `per B = 1193136480`, `per B₂₂ = per B₃₃ = 38965032`, `per B₄₄ = … = per B₇₇ = 23155580`, and the inequality fails | Kyle + Claude, 2026-11-28 | proved, internal audit pass with notes | `not_realDruryConjecture`, `A_posSemidef`, `Az_permanent`, `permanent_succ_column_zero`, `perRec_eq` in `Lab/DruryPermanent/`; independent check `audit/drury_check.py` |

Statement notes for the Auditor:
- `RealDruryConjecture` quantifies over every order `n + 2 ≥ 2` and real `A` with Mathlib's
  `Matrix.PosSemidef`; index `0` is the paper's index 1. `B = A.submatrix Fin.succ Fin.succ` and
  `B.submatrix j.succAbove j.succAbove` (for `j : Fin (n + 1)`) is `B_{k-1,k-1}` with `k = j + 2`,
  paired with `A 0 j.succ = a_1k`. `|a_1k|^2` is written with the real absolute value.
- The complex conjecture contains the real one (a real PSD matrix is Hermitian PSD), so DR-1 also
  re-proves that the complex conjecture is false; only the real case was open.
- Permanents: `permanent_succ_column_zero` (column expansion, proved from Mathlib's
  `Finset.univ_perm_fin_succ`) turns Mathlib's `Matrix.permanent` into the recursive `perRec`; each
  `7 × 7` and `6 × 6` permanent is one `decide +kernel` theorem in `Search.lean`.
