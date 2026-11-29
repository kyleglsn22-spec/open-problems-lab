import Mathlib

/-!
# Solubilizer Conjecture A.1 is false

Conjecture A.1 of "Mining Math Conjectures from LLMs: A Pruning Approach" (arXiv:2412.16177v1,
NeurIPS 2024 MATH-AI workshop): *let `G` be a non-solvable group. For any two elements
`x, y ∈ G`, if `Sol_G(x) ∩ Sol_G(y)` is non-empty, then `Sol_G(x) ∩ Sol_G(y)` contains a
non-trivial normal subgroup of `G`.* Here `Sol_G(x) = {y ∈ G | ⟨x, y⟩ is soluble}` for finite `G`.

Counterexample (Demonstrandum, artifacts repository, 2026): `G = A₅`, `x` a 5-cycle and `y = x²`
(or `y = x`). Since `A₅` is simple, a non-trivial normal subgroup is all of `A₅`; but the
involution `g = (1 2)(3 4)` is not in `Sol(x)`, because `x`, `g` and `x g` have orders 5, 2 and 3,
so `⟨x, g⟩` has order divisible by 30, hence is `A₅` (index 2 would make it normal), which is not
soluble. We refute the version with `x ≠ y`, which is implied by the version for all `x, y`.
-/

namespace OpenProblemsLab.Solubilizer

open Equiv

/-- The solubilizer `Sol_G(x) = {y | ⟨x, y⟩ is soluble}`. -/
def Sol {G : Type*} [Group G] (x : G) : Set G :=
  {y | Group.IsSolvable (Subgroup.closure ({x, y} : Set G))}

/-- Conjecture A.1, for any two (distinct) elements of a finite non-solvable group. -/
def ConjectureA1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∀ x y : G, x ≠ y → (Sol x ∩ Sol y).Nonempty →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (N : Set G) ⊆ Sol x ∩ Sol y

/-- The version quantified over all pairs `x, y` implies the one for distinct pairs. -/
def ConjectureA1AllPairs : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ¬ Group.IsSolvable G →
    ∀ x y : G, (Sol x ∩ Sol y).Nonempty →
      ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ (N : Set G) ⊆ Sol x ∩ Sol y

theorem allPairs_imp : ConjectureA1AllPairs → ConjectureA1 :=
  fun h G _ _ hG x y _ hne => h G hG x y hne

abbrev A5 := alternatingGroup (Fin 5)

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The 5-cycle `(0 1 2 3 4)`. -/
def c5 : Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
/-- Its square `(0 2 4 1 3)`. -/
def c5sq : Perm (Fin 5) := ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩
/-- The involution `(1 2)(3 4)`. -/
def inv2 : Perm (Fin 5) := ⟨![0, 2, 1, 4, 3], ![0, 2, 1, 4, 3], by decide, by decide⟩

def x : A5 := ⟨c5, by rw [Perm.mem_alternatingGroup]; decide⟩
def y : A5 := ⟨c5sq, by rw [Perm.mem_alternatingGroup]; decide⟩
def g : A5 := ⟨inv2, by rw [Perm.mem_alternatingGroup]; decide⟩

theorem y_eq : y = x ^ 2 := Subtype.ext (by decide)
theorem x_ne_y : x ≠ y := fun h => absurd (congrArg Subtype.val h) (by decide)

theorem card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem not_solvable_A5 : ¬ Group.IsSolvable A5 := by
  rw [← IsSimpleGroup.comm_iff_isSolvable]
  intro h
  have := h x g
  exact absurd (congrArg Subtype.val this) (by decide)

/-- `⟨x, g⟩ = A₅`. -/
theorem closure_x_g : Subgroup.closure ({x, g} : Set A5) = ⊤ := by
  set H := Subgroup.closure ({x, g} : Set A5)
  have hx : x ∈ H := Subgroup.subset_closure (by simp)
  have hg : g ∈ H := Subgroup.subset_closure (by simp)
  have o5 : orderOf x = 5 := orderOf_eq_prime (Subtype.ext (by decide)) (fun h => absurd
    (congrArg Subtype.val h) (by decide))
  have o2 : orderOf g = 2 := orderOf_eq_prime (Subtype.ext (by decide)) (fun h => absurd
    (congrArg Subtype.val h) (by decide))
  have o3 : orderOf (x * g) = 3 := orderOf_eq_prime (Subtype.ext (by decide)) (fun h => absurd
    (congrArg Subtype.val h) (by decide))
  have d5 := Subgroup.orderOf_dvd_natCard H hx
  have d2 := Subgroup.orderOf_dvd_natCard H hg
  have d3 := Subgroup.orderOf_dvd_natCard H (H.mul_mem hx hg)
  rw [o5] at d5; rw [o2] at d2; rw [o3] at d3
  have hidx := H.index_mul_card
  rw [card_A5] at hidx
  have hpos : 0 < Nat.card H := Nat.card_pos
  have h30 : 30 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 d3) d5
  obtain ⟨k, hk⟩ := h30
  rw [hk] at hidx
  have hk2 : k = 1 ∨ k = 2 := by
    have hdvd : 30 * k ∣ 60 := ⟨H.index, by rw [← hidx]; ring⟩
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    omega
  rcases hk2 with rfl | rfl
  · -- index 2: normal, contradicting simplicity
    have hi : H.index = 2 := by omega
    have := Subgroup.normal_of_index_eq_two hi
    rcases this.eq_bot_or_eq_top with hb | ht
    · rw [hb, Subgroup.card_bot] at hk; omega
    · exact ht
  · exact Subgroup.eq_top_of_card_eq H (by rw [hk, card_A5])

theorem g_not_mem : g ∉ Sol x := by
  intro h
  change Group.IsSolvable (Subgroup.closure ({x, g} : Set A5)) at h
  rw [closure_x_g] at h
  exact not_solvable_A5 (Group.isSolvable_of_surjective
    (f := (Subgroup.topEquiv : (⊤ : Subgroup A5) ≃* A5).toMonoidHom)
    (Subgroup.topEquiv : (⊤ : Subgroup A5) ≃* A5).surjective)

theorem one_mem_Sol {G : Type*} [Group G] (z : G) : (1 : G) ∈ Sol z := by
  change Group.IsSolvable (Subgroup.closure ({z, 1} : Set G))
  have : Subgroup.closure ({z, 1} : Set G) = Subgroup.zpowers z := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro a ha
      rcases ha with rfl | rfl
      · exact Subgroup.mem_zpowers a
      · exact one_mem _
    · exact Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))
  rw [this]
  exact Group.isSolvable_of_comm fun a b => (IsMulCommutative.is_comm (M := Subgroup.zpowers z)).comm a b

/-- **Solubilizer Conjecture A.1 is false** (already for `A₅`, `x` a 5-cycle, `y = x²`). -/
theorem not_conjectureA1 : ¬ ConjectureA1 := by
  intro h
  obtain ⟨N, hN, hne, hsub⟩ := h A5 not_solvable_A5 x y x_ne_y ⟨1, one_mem_Sol x, one_mem_Sol y⟩
  rcases hN.eq_bot_or_eq_top with hb | ht
  · exact hne hb
  · subst ht
    exact g_not_mem (hsub (Subgroup.mem_top g)).1

theorem not_conjectureA1AllPairs : ¬ ConjectureA1AllPairs :=
  fun h => not_conjectureA1 (allPairs_imp h)

end OpenProblemsLab.Solubilizer
