---
problem: Mariet–Sra conjecture (2015): for DPP kernel learning, every feasible step size a ≥ 1 in the Picard iteration L ↦ L + a L Δ L increases the log-likelihood
source: counterexample: Count ex Machina (S. Sra), "GPT, the Counterexample Machine", arXiv:2608.29595, Theorem A.10 (found by GPT-5.6, Aug 2026); conjecture: Z. Mariet and S. Sra, "Fixed-point algorithms for learning determinantal point processes", ICML 2015, arXiv:1508.00792, §2 after (2.7)
lean_statement: Lab/DppStep/Main.lean (all definitions stated by us)
status: solved (formalized)
---

# Mariet–Sra feasible-step ascent conjecture

## Statement
DPP log-likelihood of observations `Y_1, …, Y_m`: `φ(L) = ∑ᵢ log det(L_{Yᵢ}) − m log det(I + L)`.
Residual `Δ = (1/m) ∑ᵢ U_i (U_iᵀ L U_i)⁻¹ U_iᵀ − (I + L)⁻¹`. Mariet–Sra prove that the Picard step
`L + L Δ L` increases `φ`, and conjecture the same for `L + a L Δ L` with every feasible `a ≥ 1`.
Feasible means the new iterate is positive definite (their Appendix A: "this inequality can be
numerically optimized to find the largest feasible value of `a`"); Prop. A.1 gives the simpler
sufficient bound `a ≤ 1/(1 − γ)`.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| Ascent for `a = 1` | Mariet–Sra 2015, Thm 2.2 | No |
| False: `2 × 2` rational `L₀`, observations `{1}, {2}, {1,2}`, `a = 5`; `L₁` positive definite, `φ` drops | Count ex Machina 2608.29595, Thm A.10 (Table 1, row 13) | Yes (DPP-1) |
| The source's case file (count-ex-machina repo, `case.tex`) describes feasibility as the Prop. A.1 bound, which is inconsistent with its own `a = 5`; under that reading the conjecture remains open | 2608.29595 repo | — |
| Under the stricter Prop. A.1 bound (`≈ 1.9` for this `L₀`) the example does not apply; a random search of ours (200,000 kernels of order 2–3, steps near that bound) found no drop | ours, numerical only | — |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| DPP-1 | Lean: the Mariet–Sra feasible-step ascent conjecture is false, even in its non-strict form. For `L₀` above and `a = 5`, `L₁ = L₀ + 5 L₀ Δ L₀` is positive definite and `φ(L₁) < φ(L₀)` | Kyle + Claude, 2026-11-28 | proved, internal audit pass with notes | `not_marietSraConjecture`, `step_L0`, `Delta_L0`, `loglik_drop`, `L1_posDef` in `Lab/DppStep/Main.lean`; independent check `audit/dpp_step_check.py` |

Statement notes for the Auditor:
- `MarietSraConjecture` quantifies over all `n, m ≥ 1`, positive definite `L`, observation lists
  `Ys : Fin m → Finset (Fin n)`, and `a ≥ 1` with `step L Ys a` positive definite (Mathlib's
  `Matrix.PosDef`); conclusion `loglik L Ys ≤ loglik (step L Ys a) Ys`. `U Y` is the `n × |Y|`
  indicator matrix; `blk L Y = U_Yᵀ L U_Y`; inverses are Mathlib's `Matrix.inv`.
- The conjecture's text says "iteration (2.5)"; (2.5) has no step size and `a = 1` is already proved, so it is read as (2.7).
- `loglik` is `m` times Mariet–Sra's normalized `φ`, which does not change comparisons.
