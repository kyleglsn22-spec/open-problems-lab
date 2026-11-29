import Mathlib

/-!
# CV-1: a quartic in three variables whose only critical point is a local, not global, minimum

Calvert and Vamanamurthy (1980) asked whether a real polynomial whose only critical point is a
local minimum must attain its global minimum there. They answered it for quartics in two variables
(yes) and gave counterexamples of every degree `≥ 5`, leaving quartics in three or more variables
open. arXiv:2611.02068 (v1, Theorem 2.1 with `a = b = 1`) settles that case negatively with
`p(x, y, z) = y² + (1 + y) z² + (z - x (1 + y))²`. This file checks it in Lean.

Critical points are zeros of all formal partial derivatives (`MvPolynomial.pderiv`), which for
polynomials are the usual partial derivatives.
-/

namespace OpenProblemsLab.CalvertVamanamurthy

open MvPolynomial

/-- The Calvert–Vamanamurthy implication for polynomials in `n` variables of total degree at most
`d`: if `x₀` is the only critical point of `p` and a local minimum, it is a global minimum. -/
def CVProperty (n d : ℕ) : Prop :=
  ∀ (p : MvPolynomial (Fin n) ℝ) (x₀ : Fin n → ℝ), p.totalDegree ≤ d →
    (∀ x : Fin n → ℝ, (∀ i, eval x (pderiv i p) = 0) ↔ x = x₀) →
    IsLocalMin (fun x => eval x p) x₀ →
    ∀ x, eval x₀ p ≤ eval x p

/-- `p = y² + (1 + y) z² + (z - x (1 + y))²` with `x = X 0`, `y = X 1`, `z = X 2`. -/
noncomputable def p : MvPolynomial (Fin 3) ℝ :=
  X 1 ^ 2 + (1 + X 1) * X 2 ^ 2 + (X 2 - X 0 * (1 + X 1)) ^ 2

lemma eval_p (v : Fin 3 → ℝ) :
    eval v p = v 1 ^ 2 + (1 + v 1) * v 2 ^ 2 + (v 2 - v 0 * (1 + v 1)) ^ 2 := by
  simp [p]

lemma eval_pderiv_p (v : Fin 3 → ℝ) :
    eval v (pderiv 0 p) = -2 * (1 + v 1) * (v 2 - v 0 * (1 + v 1)) ∧
    eval v (pderiv 1 p) = 2 * v 1 + v 2 ^ 2 - 2 * v 0 * (v 2 - v 0 * (1 + v 1)) ∧
    eval v (pderiv 2 p) = 2 * (1 + v 1) * v 2 + 2 * (v 2 - v 0 * (1 + v 1)) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [p, pderiv_X]
    ring

/-- The origin is the only critical point of `p` (over `ℝ`). -/
theorem crit_iff (v : Fin 3 → ℝ) : (∀ i, eval v (pderiv i p) = 0) ↔ v = 0 := by
  obtain ⟨h0, h1, h2⟩ := eval_pderiv_p v
  constructor
  · intro hv
    have e0 := hv 0; have e1 := hv 1; have e2 := hv 2
    rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
    have hy : 1 + v 1 ≠ 0 := by
      intro hy
      have hz : v 2 = 0 := by rw [hy] at e2; linarith
      have : v 1 = -1 := by linarith
      rw [this, hz] at e1; norm_num at e1
    have hh : v 2 - v 0 * (1 + v 1) = 0 := by
      have : (1 + v 1) * (v 2 - v 0 * (1 + v 1)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · exact h
    have hz : v 2 = 0 := by
      rw [hh] at e2
      have : (1 + v 1) * v 2 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · exact h
    have hx : v 0 = 0 := by
      rw [hz] at hh
      have : v 0 * (1 + v 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hy
    have hy0 : v 1 = 0 := by rw [hh, hz] at e1; linarith
    funext i; fin_cases i <;> simp [hx, hy0, hz]
  · rintro rfl i
    fin_cases i
    · show eval 0 (pderiv 0 p) = 0
      rw [h0]; simp
    · show eval 0 (pderiv 1 p) = 0
      rw [h1]; simp
    · show eval 0 (pderiv 2 p) = 0
      rw [h2]; simp

/-- The origin is a local minimum: `p ≥ 0 = p(0)` wherever `y > -1`. -/
theorem isLocalMin_p : IsLocalMin (fun x => eval x p) 0 := by
  have hU : {v : Fin 3 → ℝ | -1 < v 1} ∈ nhds (0 : Fin 3 → ℝ) :=
    (isOpen_lt continuous_const (continuous_apply 1)).mem_nhds (by simp)
  filter_upwards [hU] with v hv
  change -1 < v 1 at hv
  rw [eval_p, eval_p]
  have : 0 ≤ (1 + v 1) * v 2 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  simp
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2 - v 0 * (1 + v 1))]

/-- `p(3, -2, -3) = -5 < 0 = p(0)`. -/
theorem eval_witness : eval ![3, -2, -3] p = -5 := by
  rw [eval_p]; simp; norm_num

private lemma td_one_add_X (i : Fin 3) : (1 + X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) (by simp [totalDegree_X]))

theorem totalDegree_p_le : p.totalDegree ≤ 4 := by
  unfold p
  have hX : ∀ i : Fin 3, (X i : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := fun i => by
    simp [totalDegree_X]
  have h1 : (X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
    (totalDegree_pow _ _).trans (by have := hX 1; omega)
  have h2 : ((1 + X 1) * X 2 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
    (totalDegree_mul _ _).trans (by
      have := td_one_add_X 1
      have := (totalDegree_pow (X 2 : MvPolynomial (Fin 3) ℝ) 2).trans (by have := hX 2; omega : 2 * (X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2)
      omega)
  have h3 : ((X 2 - X 0 * (1 + X 1)) ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 := by
    refine (totalDegree_pow _ _).trans ?_
    have : (X 2 - X 0 * (1 + X 1) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le ((hX 2).trans (by norm_num))
        ((totalDegree_mul _ _).trans (by have := hX 0; have := td_one_add_X 1; omega)))
    omega
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le h1 h2)) h3)

/-- **The Calvert–Vamanamurthy implication fails for quartics in three variables.** -/
theorem not_cvProperty_three_four : ¬ CVProperty 3 4 := by
  intro h
  have := h p 0 totalDegree_p_le crit_iff isLocalMin_p ![3, -2, -3]
  rw [eval_witness, eval_p] at this
  norm_num at this

end OpenProblemsLab.CalvertVamanamurthy
