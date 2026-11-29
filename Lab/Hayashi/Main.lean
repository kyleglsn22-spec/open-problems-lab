import Lab.Hayashi.Witness60

/-!
# HQ-1: the counterexample

We build the quandle `Q` (the `K`-conjugacy class of `c₀`), show it is connected, and show
that `R_{c₀}` has cycles of lengths 60 and 210 and none longer than 210.
-/

namespace OpenProblemsLab.Hayashi

open Equiv

theorem fixed_of {y : Q} {n : ℕ} (h : σ y = y) : (σ ^ n) y = y :=
  Perm.pow_apply_eq_self_of_apply_eq_self h n

theorem ne_of_val {y : Q} {n : ℕ} (h : val4 (c0 ^ n * y.1 * (c0 ^ n)⁻¹) ≠ val4 y.1) :
    (σ ^ n) y ≠ y := by
  intro h'
  apply h
  rw [← pow_val, h']

theorem eq_of_val {y : Q} {n : ℕ} (h : val4 (c0 ^ n * y.1 * (c0 ^ n)⁻¹) = val4 y.1) :
    (σ ^ n) y = y := by
  apply Subtype.ext
  rw [pow_val]
  exact val4_injective h

theorem eq_of_comm {y : Q} {n : ℕ} {e : MT} (hn : val4 (c0 ^ n) = e)
    (h : e * val4 y.1 = val4 y.1 * e) : (σ ^ n) y = y := by
  have h' : c0 ^ n * y.1 = y.1 * c0 ^ n :=
    @val4_injective (c0 ^ n * y.1) (y.1 * c0 ^ n) (by rw [val4_mul, val4_mul, hn]; exact h)
  apply Subtype.ext
  rw [pow_val, h', mul_inv_cancel_right]

theorem mem210 [Fintype Q] [DecidableEq Q] : 210 ∈ σ.cycleType := by
  apply mem_cycleType_of σ y210 210 (by norm_num) (eq_of_comm pow210 y210_210)
  · intro p hp hpn
    rcases prime_dvd_210 hp hpn with rfl | rfl | rfl | rfl
    exacts [ne_of_val y210_105, ne_of_val y210_70, ne_of_val y210_42, ne_of_val y210_30]
  · intro h
    exact ne_of_val y210_105 (fixed_of h)

theorem mem60 [Fintype Q] [DecidableEq Q] : 60 ∈ σ.cycleType := by
  apply mem_cycleType_of σ y60 60 (by norm_num) (eq_of_comm pow60 y60_60)
  · intro p hp hpn
    rcases prime_dvd_60 hp hpn with rfl | rfl | rfl
    exacts [ne_of_val y60_30, ne_of_val y60_20, ne_of_val y60_12]
  · intro h
    exact ne_of_val y60_30 (fixed_of h)

theorem sup_eq [Fintype Q] [DecidableEq Q] : σ.cycleType.sup = 210 := by
  apply le_antisymm
  · apply Multiset.sup_le.2
    intro l hl
    obtain ⟨m, hm, hlm⟩ := dvd_of_mem_cycleType' σ _ period l hl
    have hm' : m ≤ 210 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    exact (Nat.le_of_dvd (by simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega)
      hlm).trans hm'
  · exact Multiset.le_sup mem210

/-! ## Main theorem -/

/-- **Hayashi's conjecture is false**: in the connected quandle `Q` (of order 1890), the
inner automorphism `R_{c₀}` has a cycle of length 60 and longest cycle length 210. -/
theorem not_conjecture : ¬ Conjecture := by
  intro h
  classical
  have := Fintype.ofFinite Q
  have h60 := h Q connected c0q 60 mem60
  rw [sup_eq] at h60
  norm_num at h60

end OpenProblemsLab.Hayashi
