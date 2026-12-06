import Mathlib

/-!
# Erdős #840, the tent function

`box ℓ` is the indicator of `[0, ℓ)` and `tent ℓ w = ∫ box ℓ (w - y) · box ℓ y dy` its
autoconvolution. The main fact (`sum_tent_le`): for any finite set `S` of natural numbers and any
`δ > 0`, `h : ℕ`, the shifted tents `tent (h δ) (w - s δ)`, `s ∈ S`, add up to at most `h · (h δ)`,
because a half-open interval of length `h` contains at most `h` integers.
-/

open MeasureTheory Set

namespace Erdos840Lab

/-- The indicator of `[0, ℓ)`. -/
noncomputable def box (ℓ : ℝ) : ℝ → ℝ := (Ico (0 : ℝ) ℓ).indicator 1

/-- The autoconvolution of `box ℓ`. -/
noncomputable def tent (ℓ w : ℝ) : ℝ := ∫ y, box ℓ (w - y) * box ℓ y

theorem box_nonneg (ℓ x : ℝ) : 0 ≤ box ℓ x := by
  unfold box; exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

theorem box_le_one (ℓ x : ℝ) : box ℓ x ≤ 1 := by
  unfold box; exact Set.indicator_le_self' (fun _ _ => zero_le_one) x

theorem box_apply (ℓ x : ℝ) : box ℓ x = if 0 ≤ x ∧ x < ℓ then 1 else 0 := by
  unfold box; simp [Set.indicator_apply, Set.mem_Ico]

theorem measurable_box (ℓ : ℝ) : Measurable (box ℓ) :=
  measurable_const.indicator measurableSet_Ico

theorem integrable_box (ℓ : ℝ) : Integrable (box ℓ) := by
  unfold box
  rw [show ((Ico (0:ℝ) ℓ).indicator 1 : ℝ → ℝ) = (Ico (0:ℝ) ℓ).indicator (fun _ => (1:ℝ)) from rfl]
  exact (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by simp [Real.volume_Ico]))

theorem integral_box {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∫ x, box ℓ x = ℓ := by
  unfold box
  rw [show ((Ico (0:ℝ) ℓ).indicator 1 : ℝ → ℝ) = (Ico (0:ℝ) ℓ).indicator (fun _ => (1:ℝ)) from rfl,
    integral_indicator_const _ measurableSet_Ico]
  simp [Measure.real, Real.volume_Ico, hℓ]

theorem integrable_box_mul (ℓ w : ℝ) : Integrable (fun y => box ℓ (w - y) * box ℓ y) := by
  refine (integrable_box ℓ).mono' ?_ ?_
  · exact (((measurable_box ℓ).comp (measurable_const.sub measurable_id)).mul
      (measurable_box ℓ)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (box_nonneg _ _) (box_nonneg _ _))]
    exact mul_le_of_le_one_left (box_nonneg _ _) (box_le_one _ _)

theorem tent_nonneg (ℓ w : ℝ) : 0 ≤ tent ℓ w :=
  integral_nonneg fun y => mul_nonneg (box_nonneg _ _) (box_nonneg _ _)

theorem tent_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (w : ℝ) : tent ℓ w ≤ ℓ := by
  unfold tent
  calc ∫ y, box ℓ (w - y) * box ℓ y ≤ ∫ y, box ℓ y :=
        integral_mono (integrable_box_mul ℓ w) (integrable_box ℓ)
          fun _ => mul_le_of_le_one_left (box_nonneg _ _) (box_le_one _ _)
    _ = ℓ := integral_box hℓ

/-- A half-open window of length `h δ` meets the grid `δ ℕ` in at most `h` points. -/
theorem sum_box_le (S : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) (h : ℕ) (X : ℝ) :
    ∑ s ∈ S, box (h * δ) (X - s * δ) ≤ h := by
  classical
  set T := S.filter (fun s : ℕ => 0 ≤ X - s * δ ∧ X - s * δ < h * δ)
  have hsum : ∑ s ∈ S, box (h * δ) (X - s * δ) = T.card := by
    simp only [box_apply]
    rw [← Finset.sum_filter]
    simp [T]
  rw [hsum]
  -- `T` injects into the integer interval `(⌊X/δ⌋ - h, ⌊X/δ⌋]`
  set m : ℤ := ⌊X / δ⌋
  have hsub : T.map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩ ⊆ Finset.Ioc (m - h) m := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hz
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    have h1' : (s : ℝ) ≤ X / δ := by rw [le_div_iff₀ hδ]; linarith
    have h2' : X / δ - h < (s : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ]; nlinarith
    simp only [Function.Embedding.coeFn_mk, Finset.mem_Ioc]
    constructor
    · have : (m : ℝ) - h < (s : ℝ) := lt_of_le_of_lt (by linarith [Int.floor_le (X / δ)]) h2'
      exact_mod_cast this
    · exact Int.le_floor.2 (by exact_mod_cast h1')
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Int.card_Ioc, sub_sub_cancel] at hc
  simp only [Int.toNat_natCast] at hc
  exact_mod_cast hc

/-- The shifted tents over a finite set of grid points add up to at most `h · (h δ)`. -/
theorem sum_tent_le (S : Finset ℕ) {δ : ℝ} (hδ : 0 < δ) (h : ℕ) (w : ℝ) :
    ∑ s ∈ S, tent (h * δ) (w - s * δ) ≤ h * (h * δ) := by
  have hℓ : (0 : ℝ) ≤ h * δ := by positivity
  unfold tent
  rw [← integral_finsetSum _ fun s _ => integrable_box_mul _ _]
  calc ∫ y, ∑ s ∈ S, box (h * δ) (w - s * δ - y) * box (h * δ) y
      = ∫ y, (∑ s ∈ S, box (h * δ) ((w - y) - s * δ)) * box (h * δ) y := by
        congr 1; ext y; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => ?_
        congr 2; ring
    _ ≤ ∫ y, (h : ℝ) * box (h * δ) y := by
        refine integral_mono ?_ ((integrable_box _).const_mul _) fun y =>
          mul_le_mul_of_nonneg_right (sum_box_le S hδ h (w - y)) (box_nonneg _ _)
        refine (((integrable_box (h * δ)).const_mul h)).mono' ?_ ?_
        · refine (Finset.measurable_sum _ fun s _ => ?_).mul (measurable_box _) |>.aestronglyMeasurable
          exact (measurable_box _).comp ((measurable_const.sub measurable_id).sub measurable_const)
        · refine Filter.Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ =>
            box_nonneg _ _) (box_nonneg _ _))]
          exact mul_le_mul_of_nonneg_right (sum_box_le S hδ h (w - y)) (box_nonneg _ _)
    _ = h * (h * δ) := by rw [integral_const_mul, integral_box hℓ]

end Erdos840Lab
