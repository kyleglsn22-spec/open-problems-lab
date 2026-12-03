import Mathlib

/-!
# LY-1: Lin's multivariable matrix Young conjecture is false

Ando's matrix Young inequality says: for `n × n` matrices `A, B` and `1/p + 1/q = 1` there is a
unitary `U` with `U |AB*| U* ≤ |A|^p / p + |B|^q / q`. Lin (2024, Conjecture 5.1) conjectured the
multivariable version for positive semidefinite `A_1, …, A_m` and `p_j > 0` with `∑ 1/p_j = 1`:
there is a unitary `U` with `U |A_1 ⋯ A_m| U* ≤ ∑ A_j^{p_j} / p_j`, where `|X| = (X*X)^{1/2}`.

Pang (arXiv:2607.11866, Theorem 1) disproved it for every `m ≥ 4`. We check his `m = 4` case:
`A_j` is the orthogonal projection onto the line at angle `(j-1)π/6` in `ℂ²`, `j = 1..4`, and
`p = (5/2, 10, 10, 5/2)`. Then `A_j^{p_j} = A_j`, the right-hand side is `≤ (3/5) I`, and
`|A_1A_2A_3A_4| = (3√3/8) A_4` has eigenvalue `3√3/8 > 3/5`, so no unitary `U` works.

Matrix powers `A ^ (y : ℝ)` and `CFC.sqrt` are Mathlib's continuous functional calculus; `≤` is the
Loewner order (`open scoped MatrixOrder`). `List.ofFn A` multiplies `A_1 ⋯ A_m` in order.
-/

namespace OpenProblemsLab.MatrixYoung

open Matrix
open scoped MatrixOrder ComplexOrder

/-- `|X| = (Xᴴ X)^{1/2}`. -/
noncomputable def absM {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  CFC.sqrt (Xᴴ * X)

/-- **Lin's Conjecture 5.1** (multivariable matrix Young inequality). -/
def LinConjecture : Prop :=
  ∀ (n m : ℕ) (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (p : Fin m → ℝ),
    (∀ i, (A i).PosSemidef) → (∀ i, 0 < p i) → ∑ i, (p i)⁻¹ = 1 →
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      U * absM (List.ofFn A).prod * star U ≤ ∑ i, (p i)⁻¹ • (A i) ^ (p i)

/-- A Hermitian idempotent PSD matrix is fixed by every positive real power. -/
theorem rpow_of_idem {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) (hidem : P * P = P)
    {y : ℝ} (hy : 0 < y) : P ^ y = P := by
  have h0 : 0 ≤ P := hP.nonneg
  rw [CFC.rpow_eq_cfc_real h0]
  have hsa : IsSelfAdjoint P := hP.isHermitian
  have hsp : spectrum ℝ P ⊆ {0, 1} := IsIdempotentElem.spectrum_subset ℝ hidem
  calc cfc (fun x : ℝ => x ^ y) P = cfc (fun x : ℝ => x) P := by
        refine cfc_congr fun x hx => ?_
        rcases hsp hx with h | h
        · subst h; simp [Real.zero_rpow hy.ne']
        · simp only [Set.mem_singleton_iff] at h
          subst h; simp
    _ = P := cfc_id' ℝ P

/-! ## Pang's counterexample, `m = 4`, `n = 2` -/

/-- `√3` as a complex number. -/
noncomputable def r3 : ℂ := (Real.sqrt 3 : ℂ)

theorem r3_mul : r3 * r3 = 3 := by
  unfold r3; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem star_r3 : star r3 = r3 := by unfold r3; exact Complex.conj_ofReal _

theorem conj_r3 : (starRingEnd ℂ) r3 = r3 := star_r3

theorem r3_sq : r3 ^ 2 = 3 := by rw [sq, r3_mul]

/-- Unit vectors at angles `0, π/6, π/3, π/2`. -/
noncomputable def u : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![r3 / 2, 1 / 2], ![1 / 2, r3 / 2], ![0, 1]]

/-- The rank-one projections `A_j = u_j u_jᴴ`. -/
noncomputable def A (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (u j) (star (u j))

/-- Pang's exponents `p = (5/2, 10, 10, 5/2)`. -/
noncomputable def p : Fin 4 → ℝ := ![5 / 2, 10, 10, 5 / 2]

theorem A_psd (j : Fin 4) : (A j).PosSemidef := posSemidef_vecMulVec_self_star _

theorem A_eq0 : A 0 = !![1, 0; 0, 0] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [A, u, vecMulVec]
theorem A_eq1 : A 1 = !![3 / 4, r3 / 4; r3 / 4, 1 / 4] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [A, u, vecMulVec, conj_r3, map_ofNat] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))
theorem A_eq2 : A 2 = !![1 / 4, r3 / 4; r3 / 4, 3 / 4] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [A, u, vecMulVec, conj_r3, map_ofNat] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))
theorem A_eq3 : A 3 = !![0, 0; 0, 1] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [A, u, vecMulVec]

theorem A_idem0 : A 0 * A 0 = A 0 := by
  rw [A_eq0]; ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
theorem A_idem1 : A 1 * A 1 = A 1 := by
  rw [A_eq1]; ext i k; fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))
theorem A_idem2 : A 2 * A 2 = A 2 := by
  rw [A_eq2]; ext i k; fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))
theorem A_idem3 : A 3 * A 3 = A 3 := by
  rw [A_eq3]; ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem A_idem (j : Fin 4) : A j * A j = A j := by
  fin_cases j
  exacts [A_idem0, A_idem1, A_idem2, A_idem3]

/-- `c = cos³(π/6) = 3√3/8`. -/
noncomputable def c : ℂ := 3 * r3 / 8

theorem prod_eq : (List.ofFn A).prod = !![0, c; 0, 0] := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  rw [show (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) : Fin 4) = 3 from rfl,
    show (Fin.succ (Fin.succ (0 : Fin 2)) : Fin 4) = 2 from rfl,
    show (Fin.succ (0 : Fin 3) : Fin 4) = 1 from rfl, A_eq0, A_eq1, A_eq2, A_eq3]
  ext i k; fin_cases i <;> fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))

theorem star_c : star c = c := by
  unfold c; rw [star_div₀, star_mul', star_r3]; norm_num

theorem absM_eq : absM (List.ofFn A).prod = c • A 3 := by
  rw [absM, prod_eq, A_eq3]
  have hc : (0 : ℝ) ≤ 3 * Real.sqrt 3 / 8 := by positivity
  have hcc : c = ((3 * Real.sqrt 3 / 8 : ℝ) : ℂ) := by unfold c r3; push_cast; ring
  have hpsd : (c • !![(0 : ℂ), 0; 0, 1]).PosSemidef := by
    rw [hcc, ← A_eq3]
    have e : ((3 * Real.sqrt 3 / 8 : ℝ) • A 3 : Matrix (Fin 2) (Fin 2) ℂ) =
        ((3 * Real.sqrt 3 / 8 : ℝ) : ℂ) • A 3 := by
      ext i k; simp [Complex.real_smul]
    rw [← e]; exact (A_psd 3).smul hc
  rw [CFC.sqrt_eq_iff _ _ (Matrix.posSemidef_conjTranspose_mul_self _).nonneg hpsd.nonneg]
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  left; exact star_c.symm

/-- The right-hand side `∑ (1/p_j) A_j^{p_j}`. -/
noncomputable def H : Matrix (Fin 2) (Fin 2) ℂ := ∑ i, (p i)⁻¹ • (A i) ^ (p i)

theorem p_pos : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]

theorem p_sum : ∑ i, (p i)⁻¹ = 1 := by simp [Fin.sum_univ_four, p]; norm_num

/-- Unit vectors orthogonal to `u 1` and `u 2`. -/
noncomputable def w1 : Fin 2 → ℂ := ![1 / 2, -(r3 / 2)]
noncomputable def w2 : Fin 2 → ℂ := ![r3 / 2, -(1 / 2)]

/-- `(3/5) I - H = (1/10) (w₁w₁ᴴ + w₂w₂ᴴ)`, so `H ≤ (3/5) I`. -/
theorem gap_eq : (3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H =
    (1 / 10 : ℝ) • vecMulVec w1 (star w1) + (1 / 10 : ℝ) • vecMulVec w2 (star w2) := by
  have hH : H = ∑ i, (p i)⁻¹ • A i := by
    unfold H; refine Finset.sum_congr rfl fun i _ => ?_
    rw [rpow_of_idem (A i) (A_psd i) (A_idem i) (p_pos i)]
  rw [hH, Fin.sum_univ_four, A_eq0, A_eq1, A_eq2, A_eq3]
  ext i k; fin_cases i <;> fin_cases k <;>
    simp [p, w1, w2, vecMulVec, Complex.real_smul, conj_r3, map_ofNat] <;>
      (first | ring1 | (ring_nf; simp only [r3_sq]; ring_nf))

theorem gap_psd : ((3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H).PosSemidef := by
  rw [gap_eq]
  exact ((posSemidef_vecMulVec_self_star w1).smul (by norm_num)).add
    ((posSemidef_vecMulVec_self_star w2).smul (by norm_num))

/-- **LY-1.** Lin's Conjecture 5.1 is false (Pang 2026): for `m = 4`, `n = 2`, the projections onto
the lines at angles `0, π/6, π/3, π/2` and exponents `(5/2, 10, 10, 5/2)` have no unitary `U`
with `U |A₁A₂A₃A₄| U* ≤ ∑ A_j^{p_j}/p_j`, since `‖A₁A₂A₃A₄‖ = 3√3/8 > 3/5 ≥ λ_max(RHS)`. -/
theorem not_linConjecture : ¬ LinConjecture := by
  intro h
  obtain ⟨U, hU, hle⟩ := h 2 4 A p A_psd p_pos p_sum
  rw [absM_eq] at hle
  have hD : (H - U * (c • A 3) * star U).PosSemidef := hle
  have hsum := (hD.add gap_psd).conjTranspose_mul_mul_same U
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have key : Uᴴ * (H - U * (c • A 3) * star U + ((3 / 5 : ℝ) • 1 - H)) * U =
      (3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - c • A 3 := by
    rw [← Matrix.star_eq_conjTranspose,
      show H - U * (c • A 3) * star U + ((3 / 5 : ℝ) • 1 - H) =
        (3 / 5 : ℝ) • 1 - U * (c • A 3) * star U by abel,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hUU,
      show star U * (U * (c • A 3) * star U) * U = (star U * U) * (c • A 3) * (star U * U) by
        simp only [mul_assoc], hUU, one_mul, mul_one]
  rw [key] at hsum
  have h11 := hsum.diag_nonneg (i := 1)
  rw [A_eq3] at h11
  have hcc : c = ((3 * Real.sqrt 3 / 8 : ℝ) : ℂ) := by unfold c r3; push_cast; ring
  simp [hcc, Complex.real_smul] at h11
  have hre : (3 * Real.sqrt 3 / 8 : ℝ) ≤ 3 / 5 := by
    have e : ((3 : ℂ) * (Real.sqrt 3 : ℂ) / 8) = ((3 * Real.sqrt 3 / 8 : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((3 / 5 : ℂ)) = ((3 / 5 : ℝ) : ℂ) := by push_cast; ring
    rw [e, e2, Complex.real_le_real] at h11
    exact h11
  have hs : (8 / 5 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end OpenProblemsLab.MatrixYoung
