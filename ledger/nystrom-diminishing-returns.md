---
problem: Simons workshop Problem 4.6(b) (posed by M. Fornace): does the nuclear Nyström error of K = (L + γI)⁻¹ have diminishing returns when L is symmetric diagonally dominant and positive definite?
source: https://arxiv.org/abs/2607.19282 (M. J. Colbrook, Jul 2026, Theorem 1(b), Theorem 10 with t = 2); problem: Amsel et al., 2026 report of the Fall 2025 Simons workshop, Problem 4.6; independent witness also in arXiv:2608.29595
lean_statement: Lab/Nystrom/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Nyström error and diminishing returns for SDD matrices

## Statement
For symmetric positive definite `L`, `γ > 0`, `K = (L + γI)⁻¹` and an index set `S`, the column-selected Nyström
approximation is `N_S(K) = K_{:,S} K_{S,S}⁻¹ K_{S,:}` and the error is `E(S) = ‖K − N_S(K)‖_*` (nuclear norm).
Problem 4.6 asks whether `E` has diminishing returns,
`E(A) − E(A∪{i}) − E(A∪{j}) + E(A∪{i,j}) ≥ 0` for `i ≠ j ∉ A`, when `L` is (a) SDDM or (b) SDD.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| (a) True for SDDM `L` | Colbrook 2607.19282, Thm 1(a) | No |
| (b) False: `L₀ = [[3,1,−2],[1,3,−2],[−2,−2,4]]`, `γ = 1`, `A = ∅`: difference `−7/2040` | Colbrook 2607.19282, Thm 10 (`t = 2`) | Yes (NY-1) |
| Sharp failure interval `(1+√5)/2 < t < 1+√2` for the family `L(t)`; strictly SDD and nonempty-base examples (dimension 4 minimal) | Colbrook 2607.19282 | No |
| Strictly SDD `L₄` (eq. (28)), base `A = {3}`: difference `−7/20400` | Colbrook 2607.19282, §6 | Yes (NY-1) |
| Independent strictly SDD `4 × 4` witness with nonempty base | 2608.29595 (Count ex Machina) | No |

## Claims
| ID | Claim | Author (person + AI/model) | Status | Evidence |
| --- | --- | --- | --- | --- |
| NY-1 | Lean: the answer to Problem 4.6(b) is no. Colbrook's `L₀` is SDD and positive definite, and with `γ = 1` the Nyström errors are `E(∅) = 47/51`, `E({0}) = E({1}) = 9/16`, `E({0,1}) = 1/5`, so the four-point difference is `−7/2040 < 0`. Also for the stricter reading (nonempty base, strictly SDD `L`): Colbrook's `L₄` with `A = {3}` gives `−7/20400 < 0` | Kyle + Claude (Opus 5.5), 2026-11-28 | proved, internal audit pass with notes | `not_sddDiminishingReturns`, `not_strictSDDDiminishingReturnsNonempty`, `four_point_three`, `four_point_four`, `error_eq` in `Lab/Nystrom/Main.lean`; independent check `audit/nystrom_check.py` |

Statement notes for the Auditor:
- `nuclearNorm A = tr √(AᴴA)` with Mathlib's `CFC.sqrt` (matrix order from `MatrixOrder`), the usual trace norm.
  For a positive semidefinite residual it equals the trace (`nuclearNorm_of_posSemidef`).
- `nystrom K S` uses submatrices indexed by the subtype `S` and Mathlib's `Matrix.inv`; for `S = ∅` it is `0`.
- `IsSDD`: `L` symmetric and `l_ii ≥ ∑_{j≠i} |l_ij|` (Colbrook's definition, eq. after (2)).
- The report (arXiv:2602.05394, §4.1.5) only says "prove or disprove the submodularity of the nuclear Nyström
  error"; we read it, like Colbrook, as diminishing returns of the error (four-point inequality ≥ 0). Its
  motivating sentence says the Laplacian result holds "if one excludes the empty set from consideration", so a
  stricter reading allows only nonempty base sets. We cover both readings:
  `DiminishingReturns` (all `A`, empty allowed, Colbrook's (5)) is refuted with `L₀`, `A = ∅`, and
  `DiminishingReturnsNonempty` (nonempty `A`, strictly SDD `L`) is refuted with `L₄`, `A = {3}`.
- The four-point form is implied by the "for all `S ⊆ T`" form, so refuting it refutes that form too.
- Certificates (padded inverses of `K_{S,S}`, `LDLᵀ` factors of residuals and of `L₀`) come from
  `explorer/nystrom/certs.py` (untrusted); the kernel checks them over `ℚ`.

## Dead ends
None.
