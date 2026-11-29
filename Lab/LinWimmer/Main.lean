import Mathlib

/-!
# Lin–Wimmer's rank-minimization conjecture (Roth's similarity theorem) is false

Roth's similarity theorem: `AX − XB = C` has a solution iff `[[A, C], [0, B]]` and `[[A, 0], [0, B]]` are similar.
Lin and Wimmer (Bull. Aust. Math. Soc. 84 (2011) 441–443) conjectured the rank-minimization analogue: for every
field `K` and all `A ∈ K^{m×m}`, `B ∈ K^{n×n}`, `C ∈ K^{m×n}`,
  `min_X rank (AX − XB − C) = min_{P ∈ GL(m+n, K)} rank (P M_C − M_0 P)`,
where `M_C = [[A, C], [0, B]]` and `M_0 = [[A, 0], [0, B]]`.

Shi–Zhang–Zhang (arXiv 2609.07113, Section 3) disprove it with `A = B = J₂(0) ⊕ J₁(0)` and
`C = diag(1, 0, 1)`: the left side is `2`, the right side is `1`. We check this over `ℚ`.
-/

namespace OpenProblemsLab.LinWimmer

open Matrix

/-- `min_X rank (AX − XB − C)`. -/
noncomputable def alpha {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K) : ℕ :=
  sInf {r | ∃ X : Matrix (Fin m) (Fin n) K, (A * X - X * B - C).rank = r}

/-- `min_{P ∈ GL(m+n)} rank (P M_C − M_0 P)`. -/
noncomputable def gamma {K : Type*} [Field K] {m n : ℕ} (A : Matrix (Fin m) (Fin m) K)
    (B : Matrix (Fin n) (Fin n) K) (C : Matrix (Fin m) (Fin n) K) : ℕ :=
  sInf {r | ∃ P : GL (Fin m ⊕ Fin n) K,
    ((P : Matrix _ _ K) * fromBlocks A C 0 B - fromBlocks A 0 0 B * (P : Matrix _ _ K)).rank = r}

/-- The Lin–Wimmer conjecture. -/
def LinWimmerConjecture : Prop :=
  ∀ (K : Type) [Field K] (m n : ℕ) (A : Matrix (Fin m) (Fin m) K) (B : Matrix (Fin n) (Fin n) K)
    (C : Matrix (Fin m) (Fin n) K), alpha A B C = gamma A B C

/-- `A = B = J₂(0) ⊕ J₁(0)`. -/
def A0 : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]

/-- `C = diag(1, 0, 1)`. -/
def C0 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 0, 0; 0, 0, 1]

/-- Every `AX − XA − C` has rank at least `2`: a `2 × 2` minor equals `x₂₁` or `1 − x₂₁`. -/
lemma two_le_rank (X : Matrix (Fin 3) (Fin 3) ℚ) : 2 ≤ (A0 * X - X * A0 - C0).rank := by
  set M := A0 * X - X * A0 - C0
  by_cases h : X 1 0 = 0
  · -- rows/columns {1, 3}: [[x₂₁ − 1, x₂₃], [0, −1]], determinant 1 − x₂₁ = 1
    have hsub : M.submatrix ![0, 2] ![0, 2] = !![X 1 0 - 1, X 1 2; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, A0, C0, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]
    have hu : IsUnit (M.submatrix ![0, 2] ![0, 2]) := by
      rw [Matrix.isUnit_iff_isUnit_det, hsub, Matrix.det_fin_two_of, h]; norm_num
    have := rank_submatrix_le M ![0, 2] ![0, 2]
    rw [rank_of_isUnit _ hu] at this
    simpa using this
  · -- rows/columns {2, 3}: [[−x₂₁, 0], [−x₃₁, −1]], determinant x₂₁ ≠ 0
    have hsub : M.submatrix ![1, 2] ![1, 2] = !![-X 1 0, 0; -X 2 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, A0, C0, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]
    have hu : IsUnit (M.submatrix ![1, 2] ![1, 2]) := by
      rw [Matrix.isUnit_iff_isUnit_det, hsub, Matrix.det_fin_two_of]; simpa using h
    have := rank_submatrix_le M ![1, 2] ![1, 2]
    rw [rank_of_isUnit _ hu] at this
    simpa using this

lemma two_le_alpha : 2 ≤ alpha A0 A0 C0 :=
  le_csInf ⟨_, 0, rfl⟩ (by rintro r ⟨X, rfl⟩; exact two_le_rank X)

/-- The paper's `P₀` (rows/columns `1–3` are `inl`, `4–6` are `inr`). -/
def P0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℚ :=
  fromBlocks !![1, 0, 0; 0, 1, 0; 0, 0, 0] !![0, 0, 0; 1, 0, 0; 0, 1, 0]
    !![0, 0, 1; 0, 0, 0; 0, 1, 0] !![0, 0, 0; 0, 0, 1; 0, 0, 0]

/-- Its inverse. -/
def Q0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℚ :=
  fromBlocks !![1, 0, 0; 0, 0, 0; 0, 0, 0] !![0, 0, 0; 0, 0, 1; 1, 0, 0]
    !![0, 1, 0; 0, 0, 1; 0, 0, 0] !![0, 0, -1; 0, 0, 0; 0, 1, 0]

lemma P0_mul_Q0 : P0 * Q0 = 1 := by
  rw [P0, Q0, fromBlocks_multiply]
  rw [← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

lemma Q0_mul_P0 : Q0 * P0 = 1 := by
  rw [P0, Q0, fromBlocks_multiply]
  rw [← fromBlocks_one]
  congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- `P₀` as an element of `GL(6, ℚ)`. -/
def P0u : GL (Fin 3 ⊕ Fin 3) ℚ := ⟨P0, Q0, P0_mul_Q0, Q0_mul_P0⟩

/-- `P₀ M_C − M_0 P₀` has a single nonzero entry. -/
lemma diff_eq : P0 * fromBlocks A0 C0 0 A0 - fromBlocks A0 0 0 A0 * P0 =
    vecMulVec (Pi.single (Sum.inl 1) 1) (Pi.single (Sum.inr 1) 1) := by
  rw [P0, fromBlocks_multiply, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [A0, C0, vecMulVec_apply]

lemma gamma_le_one : gamma A0 A0 C0 ≤ 1 := by
  have hm : (P0 * fromBlocks A0 C0 0 A0 - fromBlocks A0 0 0 A0 * P0).rank ∈
      {r | ∃ P : GL (Fin 3 ⊕ Fin 3) ℚ, ((P : Matrix _ _ ℚ) * fromBlocks A0 C0 0 A0 -
        fromBlocks A0 0 0 A0 * (P : Matrix _ _ ℚ)).rank = r} := ⟨P0u, rfl⟩
  refine (Nat.sInf_le hm).trans ?_
  rw [diff_eq]
  exact rank_vecMulVec_le _ _

/-- **The Lin–Wimmer conjecture is false** (over `ℚ`, with `3 × 3` matrices). -/
theorem not_linWimmerConjecture : ¬ LinWimmerConjecture := by
  intro h
  have h1 := two_le_alpha
  have h2 := gamma_le_one
  rw [h ℚ 3 3 A0 A0 C0] at h1
  omega

end OpenProblemsLab.LinWimmer
