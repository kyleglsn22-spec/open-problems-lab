import Mathlib

/-!
# BS-1: the Berndt–Straub conjecture on the zeros of `S_{2n}(x; χ, χ)` is false (Pathak)

For a Dirichlet character `χ` mod `L`, the generalized Bernoulli numbers are
`B_{j,χ} = L^{j-1} ∑_{a=1}^{L} χ(a) B_j(a/L)`, and Berndt and Straub considered
`S_k(X; χ, ψ) = ∑_{s=0}^{k} B_{s,χ} B_{k-s,ψ} / (s! (k-s)!) · (L X / M)^{k-s-1}`.
Berndt–Straub (Conjecture 7.9): for a nonprincipal real character `χ`, every nonzero zero of a
nonzero `S_{2n}(x; χ, χ)` lies on the unit circle. S. Pathak, arXiv:2610.18065 (v1, Example after
Theorem 1.2), shows that for the quadratic character mod `163`,
`S₆(x; χ₁₆₃, χ₁₆₃) = (21322561 x⁴ + 64310700 x² + 21322561)/12`, which has four zeros off the unit
circle. This file checks it in Lean: the kernel computes `B_{j,χ₁₆₃}` for `j ≤ 6` from the finite
formula, and we exhibit the zero `z = i √r`, `r = (b + √(b² - 4a²))/(2a) > 1`.
-/

namespace OpenProblemsLab.BerndtStraub

open Polynomial

/-- Generalized Bernoulli numbers by the finite formula `B_{j,χ} = L^{j-1} ∑_{a=1}^L χ(a) B_j(a/L)`. -/
noncomputable def genBernoulli {L : ℕ} (χ : DirichletCharacter ℚ L) (j : ℕ) : ℚ :=
  (L : ℚ) ^ ((j : ℤ) - 1) *
    ∑ a ∈ Finset.range L, χ ((a + 1 : ℕ) : ZMod L) * (Polynomial.bernoulli j).eval (((a + 1 : ℕ) : ℚ) / L)

/-- `S_k(X; χ, χ) = ∑_{s=0}^{k} B_{s,χ} B_{k-s,χ} / (s! (k-s)!) X^{k-s-1}` (here `L = M`). The
exponent uses natural subtraction, which only matters for `s = k`, where the coefficient contains
`B_{0,χ} = 0` for nonprincipal `χ`. -/
noncomputable def S {L : ℕ} (χ : DirichletCharacter ℚ L) (k : ℕ) : ℚ[X] :=
  ∑ s ∈ Finset.range (k + 1),
    C (genBernoulli χ s * genBernoulli χ (k - s) / ((s.factorial : ℚ) * ((k - s).factorial : ℚ))) *
      X ^ (k - s - 1)

/-- **Berndt–Straub Conjecture 7.9** (for rational-valued, i.e. real, characters): if `χ` is
nonprincipal and `S_{2n}(x; χ, χ) ≠ 0`, every nonzero complex zero has absolute value `1`. -/
def BerndtStraubConjecture : Prop :=
  ∀ (L : ℕ) (χ : DirichletCharacter ℚ L), χ ≠ 1 → ∀ n : ℕ, S χ (2 * n) ≠ 0 →
    ∀ z : ℂ, z ≠ 0 → aeval z (S χ (2 * n)) = 0 → ‖z‖ = 1

/-! ### The quadratic character mod 163 -/

instance : Fact (Nat.Prime 163) := ⟨by norm_num⟩

/-- `χ₁₆₃ = (· / 163)`, the Legendre symbol mod `163`, with values in `ℚ`. -/
noncomputable def χ163 : DirichletCharacter ℚ 163 :=
  (quadraticChar (ZMod 163)).ringHomComp (Int.castRingHom ℚ)

lemma ringChar_ne_two : ringChar (ZMod 163) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

lemma χ163_apply (a : ZMod 163) :
    χ163 a = if a = 0 then 0 else if a ^ 81 = 1 then 1 else -1 := by
  unfold χ163
  rw [MulChar.ringHomComp_apply]
  split_ifs with h0 h1
  · simp [h0]
  · rw [quadraticChar_eq_pow_of_char_ne_two ringChar_ne_two h0, ZMod.card]
    simp [h1]
  · rw [quadraticChar_eq_pow_of_char_ne_two ringChar_ne_two h0, ZMod.card]
    simp [h1]

lemma χ163_ne_one : χ163 ≠ 1 := by
  intro h
  have := χ163_apply 2
  have h2 : (2 : ZMod 163) ≠ 0 := by decide +kernel
  have h81 : (2 : ZMod 163) ^ 81 ≠ 1 := by decide +kernel
  rw [h, MulChar.one_apply (isUnit_iff_ne_zero.mpr h2), if_neg h2, if_neg h81] at this
  norm_num at this

/-! ### Bernoulli polynomials up to degree 6 -/

lemma bernoulli'_five : bernoulli' 5 = 0 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose]

lemma bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]; norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_five]

/-- Explicit Bernoulli polynomials `B_j(x)`, `j ≤ 6`. -/
def bpoly (j : ℕ) (x : ℚ) : ℚ :=
  match j with
  | 0 => 1
  | 1 => x - 1 / 2
  | 2 => x ^ 2 - x + 1 / 6
  | 3 => x ^ 3 - 3 / 2 * x ^ 2 + 1 / 2 * x
  | 4 => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30
  | 5 => x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x
  | 6 => x ^ 6 - 3 * x ^ 5 + 5 / 2 * x ^ 4 - 1 / 2 * x ^ 2 + 1 / 42
  | _ => 0

lemma bernoulli_eval_eq (j : ℕ) (hj : j ≤ 6) (x : ℚ) :
    (Polynomial.bernoulli j).eval x = bpoly j x := by
  interval_cases j <;>
  · simp [Polynomial.bernoulli, Finset.sum_range_succ, Nat.choose, bernoulli_eq_bernoulli'_of_ne_one,
      bernoulli'_five, bernoulli'_six, bpoly]
    try ring

/-- The finite sum in `B_{j,χ₁₆₃}`, with `χ₁₆₃` and `B_j` made explicit (kernel-computable). -/
def gbSum (j : ℕ) : ℚ :=
  ∑ a ∈ Finset.range 163,
    (if ((a + 1 : ℕ) : ZMod 163) = 0 then 0 else if ((a + 1 : ℕ) : ZMod 163) ^ 81 = 1 then 1 else -1) *
      bpoly j (((a + 1 : ℕ) : ℚ) / 163)

lemma genBernoulli_eq (j : ℕ) (hj : j ≤ 6) :
    genBernoulli χ163 j = (163 : ℚ) ^ ((j : ℤ) - 1) * gbSum j := by
  unfold genBernoulli gbSum
  rw [show ((163 : ℕ) : ℚ) = 163 by norm_num]
  refine congrArg (fun t => (163 : ℚ) ^ ((j : ℤ) - 1) * t) (Finset.sum_congr rfl (fun a _ => ?_))
  rw [χ163_apply, bernoulli_eval_eq j hj]

lemma gbSum_vals : gbSum 0 = 0 ∧ gbSum 1 = -1 ∧ gbSum 2 = 0 ∧ gbSum 3 = 13890 / 163 ^ 2 ∧
    gbSum 4 = 0 ∧ gbSum 5 = -213225610 / 163 ^ 4 ∧ gbSum 6 = 0 := by
  decide +kernel

lemma B0 : genBernoulli χ163 0 = 0 := by rw [genBernoulli_eq 0 (by norm_num), gbSum_vals.1]; simp
lemma B1 : genBernoulli χ163 1 = -1 := by rw [genBernoulli_eq 1 (by norm_num), gbSum_vals.2.1]; norm_num
lemma B2 : genBernoulli χ163 2 = 0 := by rw [genBernoulli_eq 2 (by norm_num), gbSum_vals.2.2.1]; simp
lemma B3 : genBernoulli χ163 3 = 13890 := by
  rw [genBernoulli_eq 3 (by norm_num), gbSum_vals.2.2.2.1]; norm_num
lemma B4 : genBernoulli χ163 4 = 0 := by rw [genBernoulli_eq 4 (by norm_num), gbSum_vals.2.2.2.2.1]; simp
lemma B5 : genBernoulli χ163 5 = -213225610 := by
  rw [genBernoulli_eq 5 (by norm_num), gbSum_vals.2.2.2.2.2.1]; norm_num
lemma B6 : genBernoulli χ163 6 = 0 := by rw [genBernoulli_eq 6 (by norm_num), gbSum_vals.2.2.2.2.2.2]; simp

/-- `S₆(x; χ₁₆₃, χ₁₆₃)` evaluated anywhere: `(21322561 z⁴ + 64310700 z² + 21322561)/12`. -/
lemma aeval_S6 (z : ℂ) :
    aeval z (S χ163 6) = (21322561 * z ^ 4 + 64310700 * z ^ 2 + 21322561) / 12 := by
  simp only [S, Finset.sum_range_succ, Finset.sum_range_zero, map_add, map_mul, aeval_C, map_pow,
    aeval_X, B0, B1, B2, B3, B4, B5, B6]
  norm_num [Nat.factorial]
  rw [B1, B3, B5]
  push_cast
  ring

lemma S6_ne_zero : S χ163 6 ≠ 0 := by
  intro h
  have := aeval_S6 0
  rw [h] at this
  norm_num at this

/-- **The Berndt–Straub conjecture is false.** -/
theorem not_berndtStraubConjecture : ¬ BerndtStraubConjecture := by
  intro h
  set a : ℝ := 21322561
  set b : ℝ := 64310700
  have hD : 0 ≤ b ^ 2 - 4 * a ^ 2 := by norm_num [a, b]
  set r : ℝ := (b + Real.sqrt (b ^ 2 - 4 * a ^ 2)) / (2 * a) with hr
  have hsq : Real.sqrt (b ^ 2 - 4 * a ^ 2) ^ 2 = b ^ 2 - 4 * a ^ 2 := Real.sq_sqrt hD
  have ha : a ≠ 0 := by norm_num [a]
  have key : (b + Real.sqrt (b ^ 2 - 4 * a ^ 2)) ^ 2 - 2 * b * (b + Real.sqrt (b ^ 2 - 4 * a ^ 2))
      + 4 * a ^ 2 = 0 := by linear_combination hsq
  have hroot : a * r ^ 2 - b * r + a = 0 := by
    have : a * r ^ 2 - b * r + a = ((b + Real.sqrt (b ^ 2 - 4 * a ^ 2)) ^ 2 -
        2 * b * (b + Real.sqrt (b ^ 2 - 4 * a ^ 2)) + 4 * a ^ 2) / (4 * a) := by
      rw [hr]; field_simp; ring
    rw [this, key, zero_div]
  have hr1 : 1 < r := by
    have h2a : (0 : ℝ) < 2 * a := by norm_num [a]
    have hab : 2 * a < b := by norm_num [a, b]
    rw [hr, lt_div_iff₀ h2a]
    linarith [Real.sqrt_nonneg (b ^ 2 - 4 * a ^ 2)]
  have hr0 : 0 < r := by linarith
  set z : ℂ := Complex.I * (Real.sqrt r : ℂ)
  have hz2 : z ^ 2 = -(r : ℂ) := by
    simp only [z, mul_pow, Complex.I_sq]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr0.le]; ring
  have hz0 : z ≠ 0 := by
    intro h0
    have := congrArg (· ^ 2) h0
    simp only [hz2] at this
    have : (r : ℂ) = 0 := by simpa using this
    exact hr0.ne' (by exact_mod_cast this)
  have hzero : aeval z (S χ163 (2 * 3)) = 0 := by
    rw [show 2 * 3 = 6 from rfl, aeval_S6]
    have : z ^ 4 = (r : ℂ) ^ 2 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz2]; ring
    rw [this, hz2]
    have : ((a * r ^ 2 - b * r + a : ℝ) : ℂ) = 0 := by rw [hroot]; simp
    simp only [a, b] at this
    push_cast at this
    linear_combination this / 12
  have hnorm := h 163 χ163 χ163_ne_one 3 S6_ne_zero z hz0 hzero
  have : ‖z‖ = Real.sqrt r := by
    simp [z, Complex.norm_real, Real.sqrt_nonneg]
  rw [this] at hnorm
  have : Real.sqrt r > 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hr1
  linarith

end OpenProblemsLab.BerndtStraub
