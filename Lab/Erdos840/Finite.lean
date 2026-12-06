import Lab.Erdos840.Counting
import Lab.Erdos840.Tent

/-!
# Erdős #840, the finite autoconvolution bound

Call `C` *admissible* if it satisfies the defining inequality of Tao's constant 1a
(`Constant1a.C1a` in formal-conjectures is the supremum of the admissible `C`):
`C (∫_{-1/4}^{1/4} f)² ≤ sup_{|t| ≤ 1/2} (f ∗ f)(t)` for every non-negative `f ∈ L²`.

**Finite bound (`finite_bound`).** If `C` is admissible, `A ⊆ {1, …, N}` has `k` elements, `h ≥ 1`,
and `E = #{(a, b) ∈ A² : a ≤ b} - |A + A|` is the number of sums lost to repetition, then
`C k² ≤ 4 (N + h) (1 + E / h)`.

Proof: apply admissibility to `f = Σ_{a ∈ A} 1_{[aδ - 1/4, aδ - 1/4 + hδ)}` with
`δ = 1 / (2 (N + h))`. Then `∫ f = k h δ`, and `(f ∗ f)(t)` is a sum of tents over the pairs of
`A`; repeated sums cost at most `hδ` each and distinct sums at most `h · hδ` in total.
-/

open MeasureTheory Set Finset
open scoped Pointwise

namespace Erdos840Lab

/-- The defining inequality of Tao's constant 1a, for the constant `C`. -/
def Admissible (C : ℝ) : Prop :=
  ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 →
    C * (∫ x in (- 1 / 4)..(1 / 4), f x) ^ 2
      ≤ sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)}

/-- A shifted box is the indicator of a half-open interval. -/
theorem box_sub_eq (ℓ p : ℝ) :
    (fun x => box ℓ (x - p)) = (Ico p (p + ℓ)).indicator (fun _ => (1 : ℝ)) := by
  ext x
  simp only [box_apply, Set.indicator_apply, Set.mem_Ico]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem memLp_box_sub (ℓ p : ℝ) : MemLp (fun x => box ℓ (x - p)) 2 := by
  rw [box_sub_eq]
  exact memLp_indicator_const 2 measurableSet_Ico 1 (Or.inr (by simp [Real.volume_Ico]))

/-- Autoconvolution of two shifted boxes. -/
theorem integral_box_mul_box (ℓ p q t : ℝ) :
    ∫ x, box ℓ (t - x - p) * box ℓ (x - q) = tent ℓ (t - p - q) := by
  unfold tent
  rw [← integral_sub_right_eq_self (fun y => box ℓ (t - p - q - y) * box ℓ y) q]
  congr 1; ext x; congr 2; ring

theorem integrable_box_prod (ℓ u v t : ℝ) :
    Integrable (fun x => box ℓ (t - x - u) * box ℓ (x - v)) := by
  refine ((integrable_box ℓ).comp_sub_right v).mono' ?_ ?_
  · exact (((measurable_box ℓ).comp ((measurable_const.sub measurable_id).sub measurable_const)).mul
      ((measurable_box ℓ).comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (box_nonneg _ _) (box_nonneg _ _))]
    exact mul_le_of_le_one_left (box_nonneg _ _) (box_le_one _ _)

/-- Sum over ordered pairs is at most twice the sum over pairs with `a ≤ b`, for a symmetric
non-negative weight. -/
theorem sum_product_le_two_pairs (A : Finset ℕ) (F : ℕ → ℕ → ℝ) (hF0 : ∀ a b, 0 ≤ F a b)
    (hFs : ∀ a b, F a b = F b a) :
    ∑ a ∈ A, ∑ b ∈ A, F a b ≤ 2 * ∑ p ∈ pairs A, F p.1 p.2 := by
  classical
  rw [← Finset.sum_product' (f := F)]
  rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun p : ℕ × ℕ => p.1 ≤ p.2)]
  have h2 : ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2), F p.1 p.2 ≤
      ∑ p ∈ pairs A, F p.1 p.2 := by
    have himg : ((A ×ˢ A).filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2)).image Prod.swap ⊆ pairs A := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.1 hq
      simp only [pairs, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hq1 ⊢
      exact ⟨⟨hq1.2, hq1.1⟩, le_of_lt (not_le.1 hq2)⟩
    calc ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2), F p.1 p.2
        = ∑ p ∈ ((A ×ˢ A).filter (fun p : ℕ × ℕ => ¬ p.1 ≤ p.2)).image Prod.swap, F p.1 p.2 := by
          rw [Finset.sum_image (fun x _ y _ h => Prod.swap_injective h)]
          exact Finset.sum_congr rfl fun p _ => hFs _ _
      _ ≤ ∑ p ∈ pairs A, F p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun p _ _ => hF0 _ _
  have h1 : ∑ p ∈ (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 ≤ p.2), F p.1 p.2 =
      ∑ p ∈ pairs A, F p.1 p.2 := rfl
  linarith

/-- The pair sums of `A` with `a ≤ b` are exactly the sumset `A + A`. -/
theorem image_pairs (A : Finset ℕ) : (pairs A).image (fun p => p.1 + p.2) = A + A := by
  classical
  ext s
  simp only [Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_add]
  constructor
  · rintro ⟨p, ⟨⟨ha, hb⟩, -⟩, rfl⟩; exact ⟨p.1, ha, p.2, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases le_total a b with h | h
    · exact ⟨(a, b), ⟨⟨ha, hb⟩, h⟩, rfl⟩
    · exact ⟨(b, a), ⟨⟨hb, ha⟩, h⟩, add_comm b a⟩

/-- **The finite bound.** -/
theorem finite_bound {C : ℝ} (hC : Admissible C) (A : Finset ℕ) (N h : ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hh : 1 ≤ h) :
    C * (A.card : ℝ) ^ 2 ≤
      4 * ((N : ℝ) + h) * (1 + (((pairs A).card : ℝ) - (A + A).card) / h) := by
  classical
  set k : ℝ := (A.card : ℝ) with hkdef
  set E : ℝ := ((pairs A).card : ℝ) - (A + A).card
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hNh : (0 : ℝ) < N + h := by positivity
  set δ : ℝ := 1 / (2 * ((N : ℝ) + h)) with hδdef
  have hδ : 0 < δ := by positivity
  set ℓ : ℝ := h * δ with hℓdef
  have hℓ : 0 < ℓ := by positivity
  set p : ℕ → ℝ := fun a => a * δ - 1 / 4
  set f : ℝ → ℝ := fun x => ∑ a ∈ A, box ℓ (x - p a) with hfdef
  have hf0 : 0 ≤ f := fun x => Finset.sum_nonneg fun a _ => box_nonneg _ _
  have hfL : MemLp f 2 := by
    have : f = ∑ a ∈ A, (fun x => box ℓ (x - p a)) := by ext x; simp [hfdef]
    rw [this]; exact memLp_finsetSum' _ fun a _ => memLp_box_sub _ _
  -- the integral of `f` over `[-1/4, 1/4]`
  have hint : ∫ x in (- 1 / 4)..(1 / 4), f x = k * ℓ := by
    have hsub : ∀ a ∈ A, Ico (p a) (p a + ℓ) ⊆ Ioc (- 1 / 4 : ℝ) (1 / 4) := by
      intro a ha
      have ha' := Finset.mem_Icc.1 (hA ha)
      have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha'.1
      have h2 : (a : ℝ) ≤ N := by exact_mod_cast ha'.2
      have hpa : p a = a * δ - 1 / 4 := rfl
      have hk1 : (a : ℝ) * δ + ℓ ≤ 1 / 2 := by
        rw [hℓdef, ← add_mul, hδdef]
        rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
      intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      constructor
      · have : 0 < (a : ℝ) * δ := by positivity
        linarith
      · linarith
    rw [intervalIntegral.integral_of_le (by norm_num)]
    rw [integral_finsetSum _ fun a _ => ((integrable_box ℓ).comp_sub_right (p a)).integrableOn]
    rw [Finset.sum_congr rfl (g := fun _ => ℓ) ?_]
    · simp [k]
    intro a ha
    rw [show (fun x => box ℓ (x - p a)) = (Ico (p a) (p a + ℓ)).indicator (fun _ => (1:ℝ))
      from box_sub_eq ℓ (p a)]
    rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.2 (hsub a ha)]
    simp [Measure.real, Real.volume_Ico, hℓ.le]
  -- the autoconvolution is bounded
  have hconv : ∀ t : ℝ, ∫ x, f (t - x) * f x ≤ 2 * (h * ℓ + ℓ * E) := by
    intro t
    set w : ℝ := t + 1 / 2
    have hexp : ∫ x, f (t - x) * f x =
        ∑ a ∈ A, ∑ b ∈ A, tent ℓ (w - ((a + b : ℕ) : ℝ) * δ) := by
      have hfun : (fun x => f (t - x) * f x) =
          fun x => ∑ b ∈ A, ∑ a ∈ A, box ℓ (t - x - p a) * box ℓ (x - p b) := by
        ext x; simp only [hfdef, Finset.sum_mul, Finset.mul_sum]
      rw [hfun, integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
        integrable_box_prod ℓ (p a) (p b) t, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun a _ => integrable_box_prod ℓ (p a) (p b) t]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_box_mul_box]
      congr 1; simp only [p, w]; push_cast; ring
    rw [hexp]
    have hsym := sum_product_le_two_pairs A (fun a b => tent ℓ (w - ((a + b : ℕ) : ℝ) * δ))
      (fun a b => tent_nonneg _ _) (fun a b => by rw [add_comm])
    have himg := sum_le_image_add (pairs A) (fun q : ℕ × ℕ => q.1 + q.2)
      (fun s : ℕ => tent ℓ (w - (s : ℝ) * δ)) ℓ (fun s => tent_le hℓ.le _)
    rw [image_pairs] at himg
    have htent := sum_tent_le (A + A) hδ h w
    have : ∑ q ∈ pairs A, tent ℓ (w - ((q.1 + q.2 : ℕ) : ℝ) * δ) ≤ h * ℓ + ℓ * E := by
      calc _ ≤ ∑ s ∈ A + A, tent ℓ (w - (s : ℝ) * δ) + ℓ * E := himg
        _ ≤ h * ℓ + ℓ * E := by rw [hℓdef]; linarith
    linarith
  have hS : sSup {∫ x, f (t - x) * f x | t ∈ Icc (- 1 / 2 : ℝ) (1 / 2)} ≤ 2 * (h * ℓ + ℓ * E) := by
    refine csSup_le ⟨_, 0, by norm_num, rfl⟩ ?_
    rintro _ ⟨t, -, rfl⟩
    exact hconv t
  have hmain := (hC hf0 hfL).trans hS
  rw [hint] at hmain
  -- algebra: `C k² ℓ² ≤ 2ℓ(h + E)` gives the claim
  have key : C * k ^ 2 * ℓ ≤ 2 * (h + E) := by
    have : C * k ^ 2 * ℓ * ℓ ≤ 2 * (h + E) * ℓ := by nlinarith
    exact le_of_mul_le_mul_right this hℓ
  have hℓ' : ℓ = h / (2 * ((N : ℝ) + h)) := by rw [hℓdef, hδdef]; ring
  rw [hℓ'] at key
  have hpos : (0 : ℝ) < h / (2 * ((N : ℝ) + h)) := by positivity
  have : C * k ^ 2 ≤ 2 * (h + E) / (h / (2 * ((N : ℝ) + h))) := by
    rw [le_div_iff₀ hpos]; linarith
  calc C * k ^ 2 ≤ 2 * (h + E) / (h / (2 * ((N : ℝ) + h))) := this
    _ = 4 * ((N : ℝ) + h) * (1 + E / h) := by field_simp; ring

end Erdos840Lab
