import Lab.Erdos840.Finite
import FormalConjectures.ErdosProblems.«840»
import FormalConjectures.OptimizationConstants.«1a»

/-!
# Erdős #840: quasi-Sidon constants and Tao's autocorrelation constant 1a

**Theorem (`sq_mul_C1a_le`).** Every quasi-Sidon constant `c` (in the sense of
`Erdos840.IsQuasiSidonConstant` from formal-conjectures) satisfies `c² · C1a ≤ 4`, where `C1a` is
Tao's optimization constant 1a (`Constant1a.C1a` from formal-conjectures).

**Corollary (`le_of_C1a_ge`).** If `131/100 ≤ C1a`, then every quasi-Sidon constant is at most
`20/√131 = 1.74740…`. The hypothesis `131/100 ≤ C1a` is a Lean theorem of P. Akhtyamov
(Palomar entry PALOMAR-2026-11-27-000088 v2, stated against the same `Constant1a.C1a`; it is built
with a newer Lean toolchain, so here it is a hypothesis).

The finite input is `Erdos840Lab.finite_bound`. For the limit, fix `ε > 0` and take `h = ⌈εN⌉`:
the number `E_N` of lost sums is `o(N)`, so `C k_N² / N ≤ 4 (1 + ε + 1/N)(1 + E_N / (εN))` tends to
`4(1 + ε)`, while the left side tends to `C c²`.
-/

open Filter Asymptotics Topology Finset
open scoped Pointwise

namespace Erdos840Lab

/-- Quasi-Sidon constants are non-negative. -/
theorem nonneg_of_isQuasiSidonConstant {c : ℝ} (hc : Erdos840.IsQuasiSidonConstant c) : 0 ≤ c := by
  by_contra! hneg
  obtain ⟨A, -, hk, -⟩ := hc
  have hv : ∀ᶠ N : ℕ in atTop, c * Real.sqrt N ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact mul_ne_zero hneg.ne (Real.sqrt_ne_zero'.2 (by exact_mod_cast hN))
  have ht := (isEquivalent_iff_tendsto_one hv).1 hk
  have hle : ∀ᶠ N : ℕ in atTop, ((#(A N) : ℝ) / (c * Real.sqrt N)) ≤ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact div_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.sqrt_nonneg _))
  have := le_of_tendsto ht hle
  norm_num at this

/-- **Main estimate.** If `C` is admissible for constant 1a, every quasi-Sidon constant `c`
satisfies `c² · C ≤ 4`. -/
theorem sq_mul_le_of_admissible {c C : ℝ} (hc : Erdos840.IsQuasiSidonConstant c)
    (hC : Admissible C) : c ^ 2 * C ≤ 4 := by
  have hc0 := nonneg_of_isQuasiSidonConstant hc
  rcases hc0.eq_or_lt with rfl | hcpos
  · norm_num
  obtain ⟨A, hAsub, hk, hs⟩ := hc
  -- `k_N / √N → c` and `k_N² / N → c²`
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hk2 : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) ^ 2 / N) atTop (𝓝 (c ^ 2)) := by
    refine (((hk.mul hk).div (IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)))).congr_right
      (w := fun _ ↦ c ^ 2) ?_).tendsto_const.congr' ?_
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
      simp only [Pi.mul_apply, Pi.div_apply]
      rw [show c * Real.sqrt N * (c * Real.sqrt N) = c ^ 2 * (Real.sqrt N * Real.sqrt N) by ring,
        hsq]
      field_simp
    · exact Eventually.of_forall fun N => by simp [Pi.mul_apply, Pi.div_apply, sq]
  have hkN : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) / N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (#(A N) : ℝ) / Real.sqrt N) atTop (𝓝 c) := by
      refine ((hk.div (IsEquivalent.refl (u := fun N : ℕ ↦ Real.sqrt N))).congr_right
        (w := fun _ ↦ c) ?_).tendsto_const
      filter_upwards [eventually_gt_atTop 0] with N hN
      have : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hN)
      simp only [Pi.div_apply]; field_simp
    have h2 : Tendsto (fun N : ℕ ↦ (Real.sqrt N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have h3 := h1.mul h2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    have : Real.sqrt N ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast hN)
    show (#(A N) : ℝ) / Real.sqrt N * (Real.sqrt N)⁻¹ = (#(A N) : ℝ) / N
    rw [← div_eq_mul_inv, div_div, hsq]
  -- `|A_N + A_N| / N → c²/2` (as in the upstream proof of `erdos_freud_upper`)
  have hk1 := hk.sub_isLittleO (w := fun _ ↦ (1 : ℝ))
    (isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp
      (Tendsto.const_mul_atTop hcpos hsqrt))))
  have hCh := ((hk.mul hk1).div (IsEquivalent.refl (u := fun _ : ℕ ↦ (2 : ℝ)))).congr_left
    (w := fun N ↦ ((#(A N)).choose 2 : ℝ))
    (Eventually.of_forall fun N ↦ by simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply,
      Nat.cast_choose_two])
  have hlim : Tendsto (fun N : ℕ ↦ (#(A N + A N) : ℝ) / N) atTop (𝓝 (c ^ 2 / 2)) := by
    refine (((hs.trans hCh).div (IsEquivalent.refl (u := fun N : ℕ ↦ (N : ℝ)))).congr_right
      (w := fun _ ↦ c ^ 2 / 2) ?_).tendsto_const
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    simp only [Pi.mul_apply, Pi.div_apply]
    rw [show c * Real.sqrt N * (c * Real.sqrt N) = c ^ 2 * (Real.sqrt N * Real.sqrt N) by ring,
      hsq]
    field_simp
  -- the number of lost sums is `o(N)`
  set E : ℕ → ℝ := fun N => (#(pairs (A N)) : ℝ) - #(A N + A N) with hEdef
  have hE0 : ∀ N, 0 ≤ E N := by
    intro N
    have := Finset.card_image_le (s := pairs (A N)) (f := fun p => p.1 + p.2)
    rw [image_pairs] at this
    simp only [hEdef, sub_nonneg]; exact_mod_cast this
  have hEup : ∀ N, E N ≤ ((#(A N) : ℝ) ^ 2 + #(A N)) / 2 - #(A N + A N) := by
    intro N
    have := card_pairs_le (A N)
    have h' : (2 : ℝ) * #(pairs (A N)) ≤ (#(A N) : ℝ) ^ 2 + #(A N) := by exact_mod_cast this
    simp only [hEdef]; linarith
  have hEN : Tendsto (fun N => E N / N) atTop (𝓝 0) := by
    have hup : Tendsto (fun N : ℕ => ((#(A N) : ℝ) ^ 2 / N + (#(A N) : ℝ) / N) / 2
        - (#(A N + A N) : ℝ) / N) atTop (𝓝 0) := by
      have := ((hk2.add hkN).div_const 2).sub hlim
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · exact Eventually.of_forall fun N => div_nonneg (hE0 N) (Nat.cast_nonneg _)
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have h := hEup N
      rw [div_le_iff₀ hNpos]
      have : (((#(A N) : ℝ) ^ 2 / N + (#(A N) : ℝ) / N) / 2 - (#(A N + A N) : ℝ) / N) * N
          = ((#(A N) : ℝ) ^ 2 + #(A N)) / 2 - #(A N + A N) := by field_simp
      linarith
  -- for each `ε > 0`, `c² C ≤ 4 (1 + ε)`
  have hε : ∀ ε : ℝ, 0 < ε → c ^ 2 * C ≤ 4 * (1 + ε) := by
    intro ε hε
    have hR : Tendsto (fun N : ℕ => 4 * (1 + ε + 1 / (N : ℝ)) * (1 + (E N / N) / ε)) atTop
        (𝓝 (4 * (1 + ε))) := by
      have h1 : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have := ((h1.const_add (1 + ε)).const_mul 4).mul ((hEN.div_const ε).const_add 1)
      simpa using this
    have hL : Tendsto (fun N : ℕ => C * ((#(A N) : ℝ) ^ 2 / N)) atTop (𝓝 (C * c ^ 2)) :=
      hk2.const_mul C
    rw [mul_comm]
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set h : ℕ := ⌈ε * N⌉₊ with hhdef
    have hh1 : ε * N ≤ h := Nat.le_ceil _
    have hh2 : (h : ℝ) < ε * N + 1 := Nat.ceil_lt_add_one (by positivity)
    have hhpos : (0 : ℝ) < h := lt_of_lt_of_le (by positivity) hh1
    have hh : 1 ≤ h := by exact_mod_cast hhpos
    have hfin := finite_bound hC (A N) N h (hAsub N) hh
    have hEN0 := hE0 N
    -- compare the two right-hand sides
    have hfac1 : ((N : ℝ) + h) / N ≤ 1 + ε + 1 / N := by
      rw [div_le_iff₀ hNpos]; field_simp; nlinarith
    have hfac2 : 1 + E N / h ≤ 1 + (E N / N) / ε := by
      rw [div_div, mul_comm (N : ℝ) ε]
      gcongr
    have hpos1 : (0 : ℝ) ≤ ((N : ℝ) + h) / N := by positivity
    have hpos2 : (0 : ℝ) ≤ 1 + E N / h := by have := div_nonneg hEN0 hhpos.le; linarith
    calc C * ((#(A N) : ℝ) ^ 2 / N) = (C * (#(A N) : ℝ) ^ 2) / N := by ring
      _ ≤ (4 * ((N : ℝ) + h) * (1 + E N / h)) / N := by
          exact div_le_div_of_nonneg_right hfin hNpos.le
      _ = 4 * (((N : ℝ) + h) / N) * (1 + E N / h) := by ring
      _ ≤ 4 * (1 + ε + 1 / N) * (1 + (E N / N) / ε) := by
          gcongr
  refine le_of_forall_pos_le_add fun ε hε0 => ?_
  have := hε (ε / 4) (by positivity)
  linarith

/-- The constant `Constant1a.C1a` of formal-conjectures is the supremum of the admissible `C`. -/
theorem C1a_eq : Constant1a.C1a = sSup {C : ℝ | Admissible C} := rfl

/-- **Theorem.** Every quasi-Sidon constant `c` satisfies `c² · C1a ≤ 4`. -/
theorem sq_mul_C1a_le {c : ℝ} (hc : Erdos840.IsQuasiSidonConstant c) :
    c ^ 2 * Constant1a.C1a ≤ 4 := by
  by_contra! hgt
  have hpos : 0 < Constant1a.C1a := by
    by_contra! hle
    nlinarith [sq_nonneg c]
  have hc2 : 0 < c ^ 2 := by
    by_contra! hle
    have : c ^ 2 = 0 := le_antisymm hle (sq_nonneg c)
    rw [this, zero_mul] at hgt; norm_num at hgt
  -- some admissible `C'` already has `c² C' > 4`
  have hlt : 4 / c ^ 2 < sSup {C : ℝ | Admissible C} := by
    rw [← C1a_eq, div_lt_iff₀ hc2]; linarith
  have hne : {C : ℝ | Admissible C}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Real.sSup_empty] at hlt
    exact absurd hlt (not_lt.2 (by positivity))
  obtain ⟨C', hC', hlt'⟩ := exists_lt_of_lt_csSup hne hlt
  have := sq_mul_le_of_admissible hc hC'
  rw [div_lt_iff₀ hc2] at hlt'
  linarith

/-- **Corollary.** Given `C1a ≥ 131/100` (Akhtyamov, Lean, Palomar PALOMAR-2026-11-27-000088 v2),
every quasi-Sidon constant is at most `20/√131 ≈ 1.7474`. -/
theorem le_of_C1a_ge (h131 : (131 / 100 : ℝ) ≤ Constant1a.C1a) {c : ℝ}
    (hc : Erdos840.IsQuasiSidonConstant c) : c ≤ 20 / Real.sqrt 131 := by
  have hc0 := nonneg_of_isQuasiSidonConstant hc
  have h := sq_mul_C1a_le hc
  have hsq : c ^ 2 ≤ 400 / 131 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg c]
  have h131pos : (0 : ℝ) < Real.sqrt 131 := by positivity
  rw [le_div_iff₀ h131pos]
  have hs : Real.sqrt 131 ^ 2 = 131 := Real.sq_sqrt (by norm_num)
  have : (c * Real.sqrt 131) ^ 2 ≤ 20 ^ 2 := by
    rw [mul_pow, hs]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (2:ℕ) ≠ 0)).1 this

end Erdos840Lab
