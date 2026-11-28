import Mathlib

/-!
# NY-1: diagonal dominance does not give diminishing Nyström error reductions

Let `L` be symmetric positive definite, `γ > 0` and `K = (L + γI)⁻¹`. For an index set `S`, the
column-selected Nyström approximation is `N_S(K) = K_{:,S} K_{S,S}⁻¹ K_{S,:}` and its error is the
nuclear norm `E(S) = ‖K − N_S(K)‖_*`. Problem 4.6 of the 2026 Simons workshop report (Amsel et al.,
posed by M. Fornace) asks whether `E` has *diminishing returns*,

  `E(A) − E(A ∪ {i}) − E(A ∪ {j}) + E(A ∪ {i, j}) ≥ 0`   (`i, j ∉ A`, `i ≠ j`),

when `L` is (a) SDDM or (b) symmetric diagonally dominant (SDD). Colbrook (arXiv:2607.19282)
proved (a) and disproved (b). We check his explicit counterexample (Theorem 10, `t = 2`):

  `L₀ = !![3, 1, -2; 1, 3, -2; -2, -2, 4]`, `γ = 1`, `A = ∅`, `i = 0`, `j = 1`,

where the four-point difference is `47/51 − 9/16 − 9/16 + 1/5 = −7/2040 < 0`. We also check his
strictly SDD `4 × 4` example `L₄` (eq. (28)) with the nonempty base `A = {3}`, difference `−7/20400`,
which answers the stricter reading of the problem that only allows nonempty base sets.

The nuclear norm is defined as `tr √(AᴴA)` (continuous functional calculus); for a positive
semidefinite residual it equals the trace. Inverses and residuals are certified by rational
data that the kernel checks.
-/

namespace OpenProblemsLab.Nystrom

open Matrix
open scoped MatrixOrder

/-- The nuclear (trace) norm `‖A‖_* = tr √(AᴴA)`. -/
noncomputable def nuclearNorm {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace

/-- Column-selected Nyström approximation `K_{:,S} K_{S,S}⁻¹ K_{S,:}`. -/
noncomputable def nystrom {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  K.submatrix id (Subtype.val : S → Fin n) * (K.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n))⁻¹ *
    K.submatrix (Subtype.val : S → Fin n) id

/-- Nyström error `E(S) = ‖K − N_S(K)‖_*` for `K = (L + γI)⁻¹`. -/
noncomputable def nystromError {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  nuclearNorm ((L + γ • 1)⁻¹ - nystrom (L + γ • 1)⁻¹ S)

/-- Symmetric diagonally dominant: `L = Lᵀ` and `l_ii ≥ ∑_{j ≠ i} |l_ij|`. -/
def IsSDD {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsSymm ∧ ∀ i, ∑ j ∈ Finset.univ.erase i, |L i j| ≤ L i i

/-- Diminishing returns of the Nyström error (the four-point inequality). -/
def DiminishingReturns {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∀ (A : Finset (Fin n)) (i j : Fin n), i ∉ A → j ∉ A → i ≠ j →
    0 ≤ nystromError L γ A - nystromError L γ (insert i A) - nystromError L γ (insert j A) +
      nystromError L γ (insert i (insert j A))

/-- The positive answer to Problem 4.6(b): every positive definite SDD `L` and every `γ > 0`
give diminishing returns. -/
def SDDDiminishingReturns : Prop :=
  ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ),
    IsSDD L → L.PosDef → 0 < γ → DiminishingReturns L γ

/-! ## General lemmas -/

theorem nuclearNorm_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m] {R : Matrix m m ℝ}
    (hR : R.PosSemidef) : nuclearNorm R = R.trace := by
  unfold nuclearNorm
  rw [hR.isHermitian.eq, CFC.sqrt_mul_self R hR.nonneg]

/-- Cast from `ℚ`. -/
noncomputable abbrev c : ℚ →+* ℝ := Rat.castHom ℝ

theorem posSemidef_of_cert {m : Type*} [Fintype m] [DecidableEq m] (R U : Matrix m m ℚ)
    (d : m → ℚ) (hd : ∀ i, 0 ≤ d i) (h : R = Uᵀ * diagonal d * U) : (R.map c).PosSemidef := by
  have hD : (diagonal (c ∘ d)).PosSemidef :=
    PosSemidef.diagonal fun i => by simpa using hd i
  have := hD.conjTranspose_mul_mul_same (U.map c)
  rw [h, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero c), transpose_map]
  simpa [conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this

/-- Nyström from a padded rational inverse `P` of `K_{S,S}`. -/
theorem nystrom_of_cert {n : ℕ} (K P : Matrix (Fin n) (Fin n) ℚ) (S : Finset (Fin n))
    (hP : ∀ i j, (i ∉ S ∨ j ∉ S) → P i j = 0)
    (hinv : K.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) * P.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) = 1) :
    nystrom (K.map c) S = (K * P * K).map c := by
  have hi : ((K.map c).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n))⁻¹ =
      (P.map c).submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) := by
    apply inv_eq_right_inv
    rw [submatrix_map, submatrix_map, ← Matrix.map_mul, hinv, Matrix.map_one _ (map_zero c)
      (map_one c)]
  ext a b
  rw [nystrom, hi, Matrix.map_mul, Matrix.map_mul]
  simp only [mul_apply, submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort S (fun l => (∑ k : S, K.map c a k * P.map c k l) * K.map c l b)]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun l hl => ?_
    congr 1
    rw [Finset.sum_coe_sort S (fun k => K.map c a k * P.map c k l)]
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro k _ hk
    simp [hP k l (Or.inl hk)]
  · intro l _ hl
    rw [Finset.sum_eq_zero]
    · ring
    intro k _
    simp [hP k l (Or.inr hl)]

/-! ## Certificates -/

/-- A selected set with its padded inverse of `K_{S,S}` and an `LDLᵀ` certificate for the residual. -/
structure Cert (n : ℕ) (S : Finset (Fin n)) where
  P : Matrix (Fin n) (Fin n) ℚ
  U : Matrix (Fin n) (Fin n) ℚ
  d : Fin n → ℚ

/-- What the kernel checks for a certificate. -/
def Cert.Valid {n : ℕ} {S : Finset (Fin n)} (Kq : Matrix (Fin n) (Fin n) ℚ) (C : Cert n S) : Prop :=
  C.P = Matrix.of (fun i j => if i ∈ S ∧ j ∈ S then C.P i j else 0) ∧
  Kq.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) *
    C.P.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n) = 1 ∧
  (∀ i, 0 ≤ C.d i) ∧
  Kq - Kq * C.P * Kq = C.Uᵀ * diagonal C.d * C.U

theorem K_eq {n : ℕ} (Lq Kq : Matrix (Fin n) (Fin n) ℚ) (hK : (Lq + 1) * Kq = 1) :
    (Lq.map c + (1 : ℝ) • 1)⁻¹ = Kq.map c := by
  have h1 : Lq.map c + (1 : ℝ) • 1 = (Lq + 1).map c := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  apply inv_eq_right_inv
  rw [h1, ← Matrix.map_mul, hK, Matrix.map_one _ (map_zero c) (map_one c)]

theorem error_eq {n : ℕ} (Lq Kq : Matrix (Fin n) (Fin n) ℚ) (hK : (Lq + 1) * Kq = 1)
    {S : Finset (Fin n)} (C : Cert n S) (hC : C.Valid Kq) :
    nystromError (Lq.map c) 1 S = ((Kq - Kq * C.P * Kq).trace : ℚ) := by
  obtain ⟨hP0, hinv, hd, hR⟩ := hC
  have hP : ∀ i j, (i ∉ S ∨ j ∉ S) → C.P i j = 0 := by
    intro i j hij
    rw [hP0]
    simp only [of_apply]
    rw [if_neg (by tauto)]
  unfold nystromError
  have hs : Kq.map c - (Kq * C.P * Kq).map c = (Kq - Kq * C.P * Kq).map c := by
    ext i j; simp
  rw [K_eq Lq Kq hK, nystrom_of_cert Kq C.P S hP hinv, hs,
    nuclearNorm_of_posSemidef (posSemidef_of_cert _ C.U C.d hd hR)]
  simp [trace, Matrix.map_apply]

theorem isSDD_of_cert {n : ℕ} (Lq : Matrix (Fin n) (Fin n) ℚ) (hs : Lq.IsSymm)
    (hd : ∀ i, ∑ j ∈ Finset.univ.erase i, |Lq i j| ≤ Lq i i) : IsSDD (Lq.map c) := by
  refine ⟨hs.map _, fun i => ?_⟩
  have h' : ((∑ j ∈ Finset.univ.erase i, |Lq i j| : ℚ) : ℝ) ≤ (Lq i i : ℝ) := by
    exact_mod_cast hd i
  simpa [Matrix.map_apply] using h'

theorem posDef_of_cert {n : ℕ} (Lq U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ)
    (hd : ∀ i, 0 < d i) (hU : U.det = 1) (h : Lq = Uᵀ * diagonal d * U) : (Lq.map c).PosDef := by
  have hD : (diagonal (c ∘ d)).PosDef := PosDef.diagonal fun i => by simpa using hd i
  have hdet : (U.map c).det = 1 := by
    have h2 : c U.det = (c.mapMatrix U).det := RingHom.map_det c U
    rw [hU, map_one] at h2
    exact h2.symm
  have hinj : Function.Injective (U.map c).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one))
  have := hD.conjTranspose_mul_mul_same hinj
  rw [h, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero c), transpose_map]
  simpa [conjTranspose_eq_transpose_of_trivial, Function.comp_def] using this

/-! ## Colbrook's examples: data -/

/-- Colbrook's `L₀` (Theorem 10, `t = 2`). -/
def L3q : Matrix (Fin 3) (Fin 3) ℚ := !![3, 1, -2; 1, 3, -2; -2, -2, 4]

/-- Colbrook's strictly SDD `L₄` (eq. (28)), for a nonempty base `A = {3}`. -/
def L4q : Matrix (Fin 4) (Fin 4) ℚ :=
  !![39, 10, -20, -1; 10, 39, -20, -1; -20, -20, 49, -1; -1, -1, -1, 4]

/-- `K = (L₀ + I)⁻¹`. -/
def K3 : Matrix (Fin 3) (Fin 3) ℚ := !![16 / 51, -1 / 51, 2 / 17; -1 / 51, 16 / 51, 2 / 17; 2 / 17, 2 / 17, 5 / 17]
/-- `L₀ = U3ᵀ diag(d3) U3`. -/
def U3 : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1 / 3, -2 / 3; 0, 1, -1 / 2; 0, 0, 1]
/-- Pivots of `L₀`. -/
def d3 : Fin 3 → ℚ := ![3, 8 / 3, 2]
/-- Certificate. -/
def cert3A : Cert 3 ∅ :=
  ⟨!![0, 0, 0; 0, 0, 0; 0, 0, 0],
   !![1, -1 / 16, 3 / 8; 0, 1, 2 / 5; 0, 0, 1],
   ![16 / 51, 5 / 16, 1 / 5]⟩
/-- Certificate. -/
def cert3Ai : Cert 3 {0} :=
  ⟨!![51 / 16, 0, 0; 0, 0, 0; 0, 0, 0],
   !![1, 0, 0; 0, 1, 2 / 5; 0, 0, 1],
   ![0, 5 / 16, 1 / 5]⟩
/-- Certificate. -/
def cert3Aj : Cert 3 {1} :=
  ⟨!![0, 0, 0; 0, 51 / 16, 0; 0, 0, 0],
   !![1, 0, 2 / 5; 0, 1, 0; 0, 0, 1],
   ![5 / 16, 0, 1 / 5]⟩
/-- Certificate. -/
def cert3Aij : Cert 3 {0, 1} :=
  ⟨!![16 / 5, 1 / 5, 0; 1 / 5, 16 / 5, 0; 0, 0, 0],
   !![1, 0, 0; 0, 1, 0; 0, 0, 1],
   ![0, 0, 1 / 5]⟩
/-- `K = (L₄ + I)⁻¹`. -/
def K4 : Matrix (Fin 4) (Fin 4) ℚ := !![787 / 24810, -4 / 2481, 101 / 8270, 7 / 827; -4 / 2481, 787 / 24810, 101 / 8270, 7 / 827; 101 / 8270, 101 / 8270, 124 / 4135, 9 / 827; 7 / 827, 7 / 827, 9 / 827, 170 / 827]
/-- `L₄ = U4ᵀ diag(d4) U4`. -/
def U4 : Matrix (Fin 4) (Fin 4) ℚ := !![1, 10 / 39, -20 / 39, -1 / 39; 0, 1, -20 / 49, -1 / 49; 0, 0, 1, -89 / 1601; 0, 0, 0, 1]
/-- Pivots of `L₄`. -/
def d4 : Fin 4 → ℚ := ![39, 1421 / 39, 1601 / 49, 6177 / 1601]
/-- Certificate. -/
def cert4A : Cert 4 {3} :=
  ⟨!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 827 / 170],
   !![1, -1 / 16, 3 / 8, 0; 0, 1, 2 / 5, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   ![8 / 255, 1 / 32, 1 / 50, 0]⟩
/-- Certificate. -/
def cert4Ai : Cert 4 {0, 3} :=
  ⟨!![255 / 8, 0, 0, -21 / 16; 0, 0, 0, 0; 0, 0, 0, 0; -21 / 16, 0, 0, 787 / 160],
   !![1, 0, 0, 0; 0, 1, 2 / 5, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   ![0, 1 / 32, 1 / 50, 0]⟩
/-- Certificate. -/
def cert4Aj : Cert 4 {1, 3} :=
  ⟨!![0, 0, 0, 0; 0, 255 / 8, 0, -21 / 16; 0, 0, 0, 0; 0, -21 / 16, 0, 787 / 160],
   !![1, 0, 2 / 5, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   ![1 / 32, 0, 1 / 50, 0]⟩
/-- Certificate. -/
def cert4Aij : Cert 4 {0, 1, 3} :=
  ⟨!![32, 2, 0, -7 / 5; 2, 32, 0, -7 / 5; 0, 0, 0, 0; -7 / 5, -7 / 5, 0, 249 / 50],
   !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
   ![0, 0, 1 / 50, 0]⟩

/-! ## Kernel checks -/

theorem K3_spec : (L3q + 1) * K3 = 1 := by decide +kernel
theorem K4_spec : (L4q + 1) * K4 = 1 := by decide +kernel
theorem cert3A_valid : cert3A.Valid K3 := by unfold Cert.Valid; decide +kernel
theorem cert3Ai_valid : cert3Ai.Valid K3 := by unfold Cert.Valid; decide +kernel
theorem cert3Aj_valid : cert3Aj.Valid K3 := by unfold Cert.Valid; decide +kernel
theorem cert3Aij_valid : cert3Aij.Valid K3 := by unfold Cert.Valid; decide +kernel
theorem cert4A_valid : cert4A.Valid K4 := by unfold Cert.Valid; decide +kernel
theorem cert4Ai_valid : cert4Ai.Valid K4 := by unfold Cert.Valid; decide +kernel
theorem cert4Aj_valid : cert4Aj.Valid K4 := by unfold Cert.Valid; decide +kernel
theorem cert4Aij_valid : cert4Aij.Valid K4 := by unfold Cert.Valid; decide +kernel

theorem traces3 :
    (K3 - K3 * cert3A.P * K3).trace = 47 / 51 ∧ (K3 - K3 * cert3Ai.P * K3).trace = 9 / 16 ∧
    (K3 - K3 * cert3Aj.P * K3).trace = 9 / 16 ∧ (K3 - K3 * cert3Aij.P * K3).trace = 1 / 5 := by
  decide +kernel

theorem traces4 :
    (K4 - K4 * cert4A.P * K4).trace = 47 / 510 ∧ (K4 - K4 * cert4Ai.P * K4).trace = 9 / 160 ∧
    (K4 - K4 * cert4Aj.P * K4).trace = 9 / 160 ∧ (K4 - K4 * cert4Aij.P * K4).trace = 1 / 50 := by
  decide +kernel

theorem L3_isSDD : IsSDD (L3q.map c) :=
  isSDD_of_cert _ (by decide +kernel) (by decide +kernel)

theorem L3_posDef : (L3q.map c).PosDef :=
  posDef_of_cert _ U3 d3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem L4_isSDD : IsSDD (L4q.map c) :=
  isSDD_of_cert _ (by decide +kernel) (by decide +kernel)

/-- `L₄` is even strictly diagonally dominant. -/
theorem L4_strict : ∀ i, ∑ j ∈ Finset.univ.erase i, |L4q i j| < L4q i i := by decide +kernel

theorem L4_posDef : (L4q.map c).PosDef :=
  posDef_of_cert _ U4 d4 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-! ## The counterexamples -/

/-- Colbrook's four-point difference for `L₀`, `A = ∅`: `47/51 − 9/16 − 9/16 + 1/5 = −7/2040`. -/
theorem four_point_three :
    nystromError (L3q.map c) 1 ∅ - nystromError (L3q.map c) 1 (insert 0 ∅) -
      nystromError (L3q.map c) 1 (insert 1 ∅) + nystromError (L3q.map c) 1 (insert 0 (insert 1 ∅)) =
      -7 / 2040 := by
  obtain ⟨t1, t2, t3, t4⟩ := traces3
  rw [error_eq _ _ K3_spec cert3A cert3A_valid,
    show (insert (0 : Fin 3) ∅ : Finset (Fin 3)) = {0} from rfl,
    error_eq _ _ K3_spec cert3Ai cert3Ai_valid,
    show (insert (1 : Fin 3) ∅ : Finset (Fin 3)) = {1} from rfl,
    error_eq _ _ K3_spec cert3Aj cert3Aj_valid,
    error_eq _ _ K3_spec cert3Aij cert3Aij_valid, t1, t2, t3, t4]
  norm_num

/-- Colbrook's four-point difference for `L₄` with nonempty base `A = {3}`:
`47/510 − 9/160 − 9/160 + 1/50 = −7/20400`. -/
theorem four_point_four :
    nystromError (L4q.map c) 1 {3} - nystromError (L4q.map c) 1 (insert 0 {3}) -
      nystromError (L4q.map c) 1 (insert 1 {3}) +
      nystromError (L4q.map c) 1 (insert 0 (insert 1 {3})) = -7 / 20400 := by
  obtain ⟨t1, t2, t3, t4⟩ := traces4
  rw [error_eq _ _ K4_spec cert4A cert4A_valid,
    show (insert (0 : Fin 4) {3} : Finset (Fin 4)) = {0, 3} from rfl,
    error_eq _ _ K4_spec cert4Ai cert4Ai_valid,
    show (insert (1 : Fin 4) {3} : Finset (Fin 4)) = {1, 3} from rfl,
    error_eq _ _ K4_spec cert4Aj cert4Aj_valid,
    error_eq _ _ K4_spec cert4Aij cert4Aij_valid, t1, t2, t3, t4]
  norm_num

/-- **NY-1.** The answer to Problem 4.6(b) is no: Colbrook's SDD, positive definite `L₀` with
`γ = 1` violates diminishing returns. -/
theorem not_sddDiminishingReturns : ¬ SDDDiminishingReturns := by
  intro h
  have := h 3 (L3q.map c) 1 L3_isSDD L3_posDef one_pos ∅ 0 1 (by simp) (by simp) (by decide)
  rw [four_point_three] at this
  norm_num at this

/-- Diminishing returns restricted to nonempty base sets `A`. -/
def DiminishingReturnsNonempty {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ) : Prop :=
  ∀ (A : Finset (Fin n)) (i j : Fin n), A.Nonempty → i ∉ A → j ∉ A → i ≠ j →
    0 ≤ nystromError L γ A - nystromError L γ (insert i A) - nystromError L γ (insert j A) +
      nystromError L γ (insert i (insert j A))

/-- The weaker positive answer, with only nonempty base sets and strictly SDD `L`. -/
def StrictSDDDiminishingReturnsNonempty : Prop :=
  ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ),
    IsSDD L → (∀ i, ∑ j ∈ Finset.univ.erase i, |L i j| < L i i) → L.PosDef → 0 < γ →
      DiminishingReturnsNonempty L γ

/-- **NY-1, nonempty base.** Even for strictly SDD `L` and nonempty base sets the answer is no
(Colbrook's `L₄`, `A = {3}`). -/
theorem not_strictSDDDiminishingReturnsNonempty : ¬ StrictSDDDiminishingReturnsNonempty := by
  intro h
  have hstrict : ∀ i, ∑ j ∈ Finset.univ.erase i, |(L4q.map c) i j| < (L4q.map c) i i := by
    intro i
    have h' : ((∑ j ∈ Finset.univ.erase i, |L4q i j| : ℚ) : ℝ) < (L4q i i : ℝ) := by
      exact_mod_cast L4_strict i
    simpa [Matrix.map_apply] using h'
  have := h 4 (L4q.map c) 1 L4_isSDD hstrict L4_posDef one_pos {3} 0 1 (by simp) (by decide)
    (by decide) (by decide)
  rw [four_point_four] at this
  norm_num at this

end OpenProblemsLab.Nystrom
