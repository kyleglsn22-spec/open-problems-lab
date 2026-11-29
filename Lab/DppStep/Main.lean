import Mathlib
/-!
# DPP-1: the Mariet–Sra feasible-step ascent conjecture for DPP learning is false

A determinantal point process (DPP) with positive definite kernel `L` on a ground set `{1, …, N}`
gives a subset `Y` probability `det(L_Y) / det(I + L)`. For observed subsets `Y_1, …, Y_m`
the log-likelihood is `∑ᵢ log det(L_{Yᵢ}) − m log det(I + L)` (`loglik`; Mariet–Sra use this
divided by `m`). With `U_i` the indicator matrix of `Y_i` and
`Δ = (1/m) ∑ᵢ U_i (U_iᵀ L U_i)⁻¹ U_iᵀ − (I + L)⁻¹` (`Delta`), Mariet and Sra
("Fixed-point algorithms for learning determinantal point processes", ICML 2015,
arXiv:1508.00792, §2, iteration (2.7)) consider the Picard step `L ↦ L + a L Δ L` (`step`), prove
ascent for `a = 1`, and write: "We conjecture that for all feasible values `a ≥ 1`, iteration
(2.5) is guaranteed to increase the log-likelihood." (Read as (2.7): (2.5) has no step size.) Their Appendix A calls `a` feasible when
the new iterate stays positive definite ("this inequality can be numerically optimized to find
the largest feasible value of `a`"); Prop. A.1 gives only a simpler sufficient bound.

`MarietSraConjecture` states the (weak, non-strict) form: every feasible `a ≥ 1` gives
`loglik L ≤ loglik (step L a)`. `not_marietSraConjecture` refutes it with the exact rational
`2 × 2` example of Count ex Machina (S. Sra), "GPT, the Counterexample Machine",
arXiv:2608.29595, Theorem A.10: ground set `{0, 1}`, observations `{0}`, `{1}`, `{0, 1}`,
`L₀ = [3.37200647 2.62325460; 2.62325460 6.07953037]` and `a = 5`. The new kernel `L₁` is
positive definite, but the log-likelihood drops.

Note: `a = 5` is feasible in the positive-definite sense above, not under the sufficient bound of
Prop. A.1 (which gives about `1.9` here).
-/

open Matrix

namespace OpenProblemsLab.DppStep

variable {n : ℕ}

/-- The indicator matrix `U_Y` selecting the coordinates in `Y`. -/
def U (Y : Finset (Fin n)) : Matrix (Fin n) Y ℝ := fun i j => if i = j.1 then 1 else 0

/-- The principal block `U_Yᵀ L U_Y`. -/
def blk (L : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n)) : Matrix Y Y ℝ := (U Y)ᵀ * L * U Y

theorem UtLU (Y : Finset (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) :
    blk L Y = L.submatrix Subtype.val Subtype.val := by
  ext a b
  simp [blk, U, Matrix.mul_apply, transpose_apply]

theorem UMUt (Y : Finset (Fin n)) (M : Matrix Y Y ℝ) (a b : Fin n) :
    (U Y * M * (U Y)ᵀ) a b = if h : a ∈ Y ∧ b ∈ Y then M ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := by
  have key : ∀ (c : Fin n) (f : Y → ℝ),
      (∑ y : Y, (if c = y.1 then (1 : ℝ) else 0) * f y) = if h : c ∈ Y then f ⟨c, h⟩ else 0 := by
    intro c f
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨c, h⟩]
      · simp
      · intro y hy
        have : c ≠ y.1 := fun e => hy (Subtype.ext e.symm)
        simp [this]
    · refine Finset.sum_eq_zero fun y _ => ?_
      have : c ≠ y.1 := fun e => h (e ▸ y.2)
      simp [this]
  simp only [U, Matrix.mul_apply, transpose_apply]
  simp_rw [mul_comm _ (ite _ _ _), key]
  by_cases ha : a ∈ Y <;> by_cases hb : b ∈ Y <;> simp [ha, hb]

/-- `U_Y (U_Yᵀ L U_Y)⁻¹ U_Yᵀ`. -/
noncomputable def proj (L : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  U Y * (blk L Y)⁻¹ * (U Y)ᵀ

/-- The residual `Δ = (1/m) ∑ᵢ U_i (U_iᵀ L U_i)⁻¹ U_iᵀ − (I + L)⁻¹`. -/
noncomputable def Delta {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (Ys : Fin m → Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / (m : ℝ)) • ∑ i, proj L (Ys i) - (1 + L)⁻¹

/-- The DPP log-likelihood `∑ᵢ log det (U_iᵀ L U_i) − m log det (I + L)`. -/
noncomputable def loglik {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (Ys : Fin m → Finset (Fin n)) : ℝ :=
  ∑ i, Real.log (blk L (Ys i)).det - m * Real.log (1 + L).det

/-- The Picard step `L + a L Δ L`. -/
noncomputable def step {m : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (Ys : Fin m → Finset (Fin n))
    (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  L + a • (L * Delta L Ys * L)

/-- Mariet–Sra conjecture: every feasible step size `a ≥ 1` (the new iterate stays positive
definite) does not decrease the log-likelihood. -/
def MarietSraConjecture : Prop :=
  ∀ (n m : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (Ys : Fin m → Finset (Fin n)) (a : ℝ),
    0 < m → L.PosDef → 1 ≤ a → (step L Ys a).PosDef → loglik L Ys ≤ loglik (step L Ys a) Ys

/-! ### Computing the pieces for the two observation types we need -/

theorem proj_entry (L : Matrix (Fin n) (Fin n) ℝ) (Y : Finset (Fin n)) (a b : Fin n) :
    proj L Y a b = if h : a ∈ Y ∧ b ∈ Y then
      (L.submatrix (Subtype.val : Y → Fin n) Subtype.val)⁻¹ ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := by
  rw [proj, UtLU, UMUt]

theorem det_single (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (blk L {i}).det = L i i := by
  rw [UtLU]
  let _ : Unique ({i} : Finset (Fin n)) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [det_unique]
  have h := Finset.mem_singleton.mp (default : ({i} : Finset (Fin n))).2
  simp [h]

theorem inv_single (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x y : ({i} : Finset (Fin n))) :
    (L.submatrix (Subtype.val : ({i} : Finset (Fin n)) → Fin n) Subtype.val)⁻¹ x y = (L i i)⁻¹ := by
  let _ : Unique ({i} : Finset (Fin n)) :=
    ⟨⟨⟨i, Finset.mem_singleton_self i⟩⟩, fun x => Subtype.ext (Finset.mem_singleton.mp x.2)⟩
  rw [Matrix.inv_def, det_unique, adjugate_subsingleton]
  have h := Finset.mem_singleton.mp (default : ({i} : Finset (Fin n))).2
  simp [h, Matrix.smul_apply, Subsingleton.elim x y]

theorem det_univ (L : Matrix (Fin n) (Fin n) ℝ) :
    (blk L Finset.univ).det = L.det := by
  rw [UtLU]
  exact det_submatrix_equiv_self (Equiv.subtypeUnivEquiv Finset.mem_univ) L

theorem proj_univ (L : Matrix (Fin n) (Fin n) ℝ) : proj L Finset.univ = L⁻¹ := by
  ext a b
  rw [proj_entry, dif_pos ⟨Finset.mem_univ a, Finset.mem_univ b⟩]
  have := inv_submatrix_equiv L (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := Fin n)))
    (Equiv.subtypeUnivEquiv (Finset.mem_univ (α := Fin n)))
  exact congrFun (congrFun this _) _

/-! ### The counterexample (Count ex Machina, arXiv:2608.29595, Theorem A.10) -/

/-- Ground set `{0, 1}`, observations `{0}`, `{1}`, `{0, 1}`. -/
def Ys : Fin 3 → Finset (Fin 2) := ![{0}, {1}, Finset.univ]

/-- The starting kernel `L₀` (decimals of denominator `10⁸`). -/
noncomputable def L0 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(337200647 / 100000000 : ℝ), (13116273 / 5000000 : ℝ); (13116273 / 5000000 : ℝ), (607953037 / 100000000 : ℝ)]

/-- The kernel after one Picard step with `a = 5`. -/
noncomputable def L1 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(23178989787000817259239909474749893 / 7316802310812231554689527150000000 : ℝ), (1270979440328292258211849 / 401171464763005565000000 : ℝ);
     (1270979440328292258211849 / 401171464763005565000000 : ℝ), (13960716300850755213182356974749893 / 4058258324280695345478016650000000 : ℝ)]

theorem posDef_two (x y z : ℝ) (hx : 0 < x) (hd : 0 < x * z - y ^ 2) :
    (!![x, y; y, z] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one, of_apply]
    have key : x * (v 0 * (x * v 0 + y * v 1) + v 1 * (y * v 0 + z * v 1)) =
        (x * v 0 + y * v 1) ^ 2 + (x * z - y ^ 2) * v 1 ^ 2 := by ring
    refine pos_of_mul_pos_right (a := x) ?_ hx.le
    rw [key]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> simp [h0, h1])
      rw [h1]
      have : 0 < (x * v 0) ^ 2 := by positivity
      nlinarith
    · have : 0 < (x * z - y ^ 2) * v 1 ^ 2 := by positivity
      nlinarith [sq_nonneg (x * v 0 + y * v 1)]

theorem L0_posDef : L0.PosDef := posDef_two _ _ _ (by norm_num) (by norm_num)

theorem L1_posDef : L1.PosDef := posDef_two _ _ _ (by norm_num) (by norm_num)

theorem Delta_L0 : Delta L0 Ys =
    !![(-513587335668194311576557662153790700000000 / 11053681959568893030989758994072721469351887 : ℝ), (489265117351074210949132000000000 / 10926908610556820818703588266516307 : ℝ);
       (489265117351074210949132000000000 / 10926908610556820818703588266516307 : ℝ), (-882318275114196793418859762153790700000000 / 19929141824428408433387018668278462752023077 : ℝ)] := by
  have h0 : proj L0 {0} = !![1 / (337200647 / 100000000 : ℝ), 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj_entry, inv_single, L0]
  have h1 : proj L0 {1} = !![0, 0; 0, 1 / (607953037 / 100000000 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [proj_entry, inv_single, L0]
  rw [Delta, Fin.sum_univ_three]
  simp only [Ys, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    tail_cons, head_cons, h0, h1, proj_univ]
  rw [inv_def, inv_def, det_fin_two, det_fin_two, adjugate_fin_two, adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [L0] <;> norm_num

theorem step_L0 : step L0 Ys 5 = L1 := by
  rw [step, Delta_L0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [L0, L1] <;>
    norm_num

theorem loglik_two (L : Matrix (Fin 2) (Fin 2) ℝ) :
    loglik L Ys = Real.log (L 0 0) + Real.log (L 1 1) + Real.log L.det
      - 3 * Real.log (1 + L).det := by
  have e0 : (blk L (Ys 0)).det = L 0 0 := det_single L 0
  have e1 : (blk L (Ys 1)).det = L 1 1 := det_single L 1
  have e2 : (blk L (Ys 2)).det = L.det := det_univ L
  rw [loglik, Fin.sum_univ_three, e0, e1, e2]
  norm_num

theorem log_combine (p q r s : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    Real.log p + Real.log q + Real.log r - 3 * Real.log s = Real.log (p * q * r / s ^ 3) := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- The step `a = 5` from `L₀` is feasible but lowers the log-likelihood. -/
theorem loglik_drop : loglik (step L0 Ys 5) Ys < loglik L0 Ys := by
  rw [step_L0, loglik_two, loglik_two]
  simp only [L0, L1, det_fin_two, Matrix.add_apply, Matrix.one_apply, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  norm_num only [Fin.isValue, Fin.zero_eta, Fin.mk_one, if_true, if_false, one_ne_zero, zero_ne_one]
  rw [log_combine _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    log_combine _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- **DPP-1.** The Mariet–Sra feasible-step ascent conjecture is false. -/
theorem not_marietSraConjecture : ¬ MarietSraConjecture := by
  intro h
  have := h 2 3 L0 Ys 5 (by norm_num) L0_posDef (by norm_num) (step_L0 ▸ L1_posDef)
  exact absurd this (not_le.mpr loglik_drop)

end OpenProblemsLab.DppStep
