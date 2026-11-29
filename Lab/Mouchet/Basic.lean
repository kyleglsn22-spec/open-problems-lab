import Mathlib

/-!
# Angular sums of point configurations in `ℝ³`

`F x = ∑_i ∑_{j<k, j,k ≠ i} ⟨x_j - x_i, x_k - x_i⟩ / (‖x_j - x_i‖ ‖x_k - x_i‖)`, the sum over all
triangles of the cosines of their three angles (Mouchet 2006). `two_mul_angSum` is the vertex-sum
identity `2F = ∑_i (‖v_i‖² - (N-1))` with `v_i = ∑_{j ≠ i} (x_j - x_i)/‖x_j - x_i‖`
(arXiv:2610.03207, Lemma 2.1).
-/

namespace OpenProblemsLab.Mouchet

/-- Vectors in `ℝ³` as coordinate triples. -/
abbrev V := Fin 3 → ℝ

/-- Euclidean inner product. -/
def dot (a b : V) : ℝ := ∑ t, a t * b t

/-- Euclidean norm. -/
noncomputable def nrm (a : V) : ℝ := Real.sqrt (dot a a)

/-- The angular sum of `N` points: sum over vertices `i` and pairs `j < k` of other points of the
cosine of the angle `x_j x_i x_k`. -/
noncomputable def angSum {N : ℕ} (x : Fin N → V) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j < k then
    dot (x j - x i) (x k - x i) / (nrm (x j - x i) * nrm (x k - x i)) else 0

/-- The unit vector from `x_i` to `x_j` (zero if `j = i`). -/
noncomputable def unitTo {N : ℕ} (x : Fin N → V) (i j : Fin N) : V :=
  if j ≠ i then (nrm (x j - x i))⁻¹ • (x j - x i) else 0

/-- `v_i = ∑_{j ≠ i} (x_j - x_i)/‖x_j - x_i‖`. -/
noncomputable def vsum {N : ℕ} (x : Fin N → V) (i : Fin N) : V := ∑ j, unitTo x i j

lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (b : V) :
    dot (∑ j ∈ s, f j) b = ∑ j ∈ s, dot (f j) b := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma dot_sum_right {ι : Type*} (s : Finset ι) (f : ι → V) (a : V) :
    dot a (∑ j ∈ s, f j) = ∑ j ∈ s, dot a (f j) := by
  simp only [dot, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma dot_comm (a b : V) : dot a b = dot b a := by
  simp [dot, mul_comm]

lemma dot_smul_smul (c d : ℝ) (a b : V) : dot (c • a) (d • b) = c * d * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma dot_self_nonneg (a : V) : 0 ≤ dot a a :=
  Finset.sum_nonneg (fun t _ => mul_self_nonneg (a t))

/-- For a symmetric `f` on `Fin N`: `∑∑ f = ∑ f j j + 2 ∑_{j<k} f j k`. -/
lemma sum_sum_symm {N : ℕ} (f : Fin N → Fin N → ℝ) (hf : ∀ j k, f j k = f k j) :
    ∑ j, ∑ k, f j k = ∑ j, f j j + 2 * ∑ j, ∑ k, if j < k then f j k else 0 := by
  have split : ∀ j, ∑ k, f j k =
      (∑ k, if j < k then f j k else 0) + f j j + ∑ k, if k < j then f j k else 0 := by
    intro j
    have hjj : f j j = ∑ k, if j = k then f j k else 0 := by simp
    rw [hjj, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp
    · simp [h, h.ne', not_lt.mpr h.le]
  simp_rw [split, Finset.sum_add_distrib]
  have swap : (∑ j, ∑ k, if k < j then f j k else 0) = ∑ j, ∑ k, if j < k then f j k else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    split_ifs <;> simp [hf]
  rw [swap]; ring

lemma dot_unitTo_self {N : ℕ} (x : Fin N → V) (hx : Function.Injective x) (i j : Fin N) :
    dot (unitTo x i j) (unitTo x i j) = if j ≠ i then 1 else 0 := by
  unfold unitTo
  split_ifs with h
  · rw [dot_smul_smul]
    have hpos : 0 < dot (x j - x i) (x j - x i) := by
      rcases (dot_self_nonneg (x j - x i)).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have : x j - x i = 0 := by
          funext t
          have h0 : ∀ t ∈ Finset.univ, (x j - x i) t * (x j - x i) t = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_self_nonneg _)).mp heq.symm
          simpa using h0 t (Finset.mem_univ t)
        exact h (hx (sub_eq_zero.mp this))
    unfold nrm
    have hs : Real.sqrt (dot (x j - x i) (x j - x i)) ^ 2 = dot (x j - x i) (x j - x i) :=
      Real.sq_sqrt hpos.le
    have hne : Real.sqrt (dot (x j - x i) (x j - x i)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    linarith
  · simp [dot]

lemma dot_unitTo {N : ℕ} (x : Fin N → V) (i j k : Fin N) :
    dot (unitTo x i j) (unitTo x i k) = if i ≠ j ∧ i ≠ k then
      dot (x j - x i) (x k - x i) / (nrm (x j - x i) * nrm (x k - x i)) else 0 := by
  unfold unitTo
  by_cases hj : j = i
  · subst hj; simp [dot]
  by_cases hk : k = i
  · subst hk; simp [dot]
  rw [if_pos hj, if_pos hk, if_pos ⟨Ne.symm hj, Ne.symm hk⟩, dot_smul_smul]
  field_simp

/-- **Vertex-sum identity** (arXiv:2610.03207, Lemma 2.1), for distinct points. -/
theorem two_mul_angSum {N : ℕ} (x : Fin N → V) (hx : Function.Injective x) :
    2 * angSum x = ∑ i, (dot (vsum x i) (vsum x i) - (N - 1)) := by
  unfold angSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hexp : dot (vsum x i) (vsum x i) = ∑ j, ∑ k, dot (unitTo x i j) (unitTo x i k) := by
    unfold vsum
    rw [dot_sum_left]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [dot_sum_right]
  rw [hexp, sum_sum_symm _ (fun j k => dot_comm _ _)]
  have hdiag : ∑ j, dot (unitTo x i j) (unitTo x i j) = (N : ℝ) - 1 := by
    simp_rw [dot_unitTo_self x hx i]
    rw [Finset.sum_boole]
    have : (Finset.univ.filter (fun j : Fin N => j ≠ i)).card = N - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
    rw [this]
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact i.elim0)
    push_cast [hN]
    ring
  rw [hdiag]
  have hoff : ∀ j k, (if j < k then dot (unitTo x i j) (unitTo x i k) else 0) =
      if i ≠ j ∧ i ≠ k ∧ j < k then
        dot (x j - x i) (x k - x i) / (nrm (x j - x i) * nrm (x k - x i)) else 0 := by
    intro j k
    rw [dot_unitTo]
    by_cases h1 : i ≠ j ∧ i ≠ k
    · by_cases h2 : j < k <;> simp [h1, h2]
    · simp only [h1, if_false, ite_self]
      by_cases h2 : j < k
      · simp only [h2, if_true]
        rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩)]
      · simp [h2]
  simp_rw [hoff]
  ring

end OpenProblemsLab.Mouchet
