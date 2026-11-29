---
problem: Hessian conjecture HC_n — if a polynomial φ in n variables has constant nonzero Hessian determinant, its formal Legendre transform is a polynomial (so ∇φ has a polynomial inverse)
source: https://arxiv.org/abs/2607.22198 (G. Meng, L. Yang, "A five-variable counterexample to the Hessian conjecture, and the low-dimensional status of the Jacobian and Hessian conjectures", v2, Thm 6.1)
lean_statement: Lab/Hessian/Main.lean (all definitions stated by us)
status: HC_5 refuted (formalized); HC_4 open
---

# Hessian conjecture in five variables

## Statement
Let `φ ∈ ℚ[x₁, …, xₙ]` with `det Hess φ` a nonzero constant. HC_n asserts that the gradient map
`∇φ : ℚⁿ → ℚⁿ` is invertible with polynomial inverse (equivalently, the formal Legendre transform of
`φ` is a polynomial). In particular `∇φ` would be injective.

## Known results
| Bound or result | Reference | Checked by us? |
| --- | --- | --- |
| HC_n holds for `n ≤ 3` (`n = 1` classical; `n = 2, 3` de Bondt) | cited in 2607.22198 | No |
| HC_5 fails: `Ψ = A² + 13A + 2B` (integer coefficients, degree 14, 42 monomials) has `det Hess Ψ = 128` and `∇Ψ(P₊) = ∇Ψ(P₋)` for `P± = (±1, ∓3/2, 0, 0, 0)`; hence HC_n fails for all `n ≥ 5`; only HC_4 is open | 2607.22198v2, Thm 6.1 | `n = 5` yes (HC-5) |
| JC_3 fails (Alpöge's map `F₀ + x₃F₁`, Jacobian `-2`) | Alpöge 2026, cited in 2607.22198 (already formalized: Isabelle AFP `Jacobian_Counterexample`) | Jacobian identity only (inside HC-5) |

## Claims
| ID | Claim | Author (person + AI) | Status | Evidence |
| --- | --- | --- | --- | --- |
| HC-5 | Lean: the Meng–Yang polynomial `Ψ` has Hessian determinant exactly `128` (as a polynomial over ℚ) and `∇Ψ(P₊) = ∇Ψ(P₋) = (0, 0, -1/2, 0, 0)`, so even the weak "∇φ injective" form of the Hessian conjecture fails in five variables | Kyle + Claude, 2026-11-29 | proved, internal audit pass with notes | `not_hessianConjectureDim_five`, `det_hess_Psi`, `grad_collision` in `Lab/Hessian/Main.lean`; independent check `audit/hessian_check.py` |

Statement notes for the Auditor:
- `HessianConjectureDim n` is the weak form: constant nonzero Hessian determinant ⇒ `∇φ` injective
  on `ℚⁿ`. The usual HC_n (polynomial inverse / polynomial Legendre transform) implies it, so the
  negation proved here implies the negation of the usual HC_5. Working over ℚ suffices: the same
  rational points collide over ℝ or ℂ.
- `hess φ i j = ∂ᵢ∂ⱼφ` (Mathlib `MvPolynomial.pderiv`), `gradMap φ x i = eval x (∂ᵢφ)`.
- Proof route: `key_det` is an abstract `5 × 5` determinant identity over any commutative ring
  (block matrix with lower-right block `2ffᵀ` and off-diagonal blocks `2(cfᵀ + q)`, `2(fcᵀ + r)`;
  determinant `32·det(q;f)·det(rᵀ;f)`, independent of the upper-left block). `hess_eq` shows the
  Hessian of `Ψ` has this shape with `f = F₁`, `c = ∇ₓA`, `q = r = ∂ₓF₀ + (A + 13/2)∂ₓF₁`, and
  `jac` shows the `3 × 3` determinant is Alpöge's Jacobian `-2` at `x₃ = A + 13/2`. So
  `det Hess Ψ = 32·(-2)·(-2) = 128`.

## Dead ends
None.
