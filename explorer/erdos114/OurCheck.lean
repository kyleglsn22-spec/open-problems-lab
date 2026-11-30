import EHP.MainTheorem

/-!
Erdős Problem #114, stated independently by this lab using only Mathlib notions
(1-dimensional Hausdorff measure `μH[1]` on ℂ, `Polynomial.Monic`, `natDegree`),
then closed with Teng Zhang's theorem `EHP.erdos_herzog_piranian`.

Note: deliberately no `import Mathlib`; `EHP.MainTheorem` already imports what is needed,
and importing all of Mathlib on top of ~4,700 EHP modules exceeds a 20,000 open-file limit.
-/

open Polynomial MeasureTheory

/-- The Erdős–Herzog–Piranian inequality: for every monic complex polynomial `p` of degree
`n ≥ 1`, the length of `{z : |p(z)| = 1}` is at most the length of `{z : |z^n - 1| = 1}`. -/
theorem erdos114_independent_statement :
    ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
      μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ μH[1] {z : ℂ | ‖z ^ n - 1‖ = 1} :=
  fun n p hn hp hd => (EHP.erdos_herzog_piranian n p hn hp hd).1

/-- Equality cases: equality holds exactly for `p = (X - z₀)^n - e^{iθ}`. -/
theorem erdos114_independent_equality :
    ∀ (n : ℕ) (p : ℂ[X]), 1 ≤ n → p.Monic → p.natDegree = n →
      (μH[1] {z : ℂ | ‖p.eval z‖ = 1} = μH[1] {z : ℂ | ‖z ^ n - 1‖ = 1} ↔
        ∃ (z₀ : ℂ) (θ : ℝ), p = (X - C z₀) ^ n - C (Complex.exp (θ * Complex.I))) :=
  fun n p hn hp hd => (EHP.erdos_herzog_piranian n p hn hp hd).2

#print axioms erdos114_independent_statement
#print axioms erdos114_independent_equality
#print axioms EHP.erdos_herzog_piranian
