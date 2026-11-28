import Lab.OneTwoDomination.SearchInd

/-! Part of claim OT-1, see `Lab/OneTwoDomination/Basic.lean`. -/

namespace OpenProblemsLab.OneTwoDomination

open SimpleGraph Finset

/-! ## The values -/

theorem card_ge_of_oneTwo (S : Finset (Fin 20)) (h : IsOneTwoDominating H S) : 13 ≤ S.card := by
  by_contra hc
  have hv := vec_eq (fun i => decide (i ∈ S))
  exact search12
      (decide (0 ∈ S))
      (decide (1 ∈ S))
      (decide (2 ∈ S))
      (decide (3 ∈ S))
      (decide (4 ∈ S))
      (domCond_of h 0 2 3 4 (nbr_0) (by decide) (by decide) (by decide))
      (domCond_of h 1 2 3 4 (nbr_1) (by decide) (by decide) (by decide))
      (decide (5 ∈ S))
      (domCond_of h 2 0 1 5 (nbr_2) (by decide) (by decide) (by decide))
      (decide (6 ∈ S))
      (domCond_of h 3 0 1 6 (nbr_3) (by decide) (by decide) (by decide))
      (decide (7 ∈ S))
      (domCond_of h 4 0 1 7 (nbr_4) (by decide) (by decide) (by decide))
      (decide (8 ∈ S))
      (domCond_of h 8 5 6 7 (nbr_8) (by decide) (by decide) (by decide))
      (decide (9 ∈ S))
      (domCond_of h 5 2 8 9 (nbr_5) (by decide) (by decide) (by decide))
      (decide (10 ∈ S))
      (domCond_of h 6 3 8 10 (nbr_6) (by decide) (by decide) (by decide))
      (decide (11 ∈ S))
      (domCond_of h 7 4 8 11 (nbr_7) (by decide) (by decide) (by decide))
      (decide (12 ∈ S))
      (domCond_of h 9 5 10 12 (nbr_9) (by decide) (by decide) (by decide))
      (domCond_of h 10 6 9 12 (nbr_10) (by decide) (by decide) (by decide))
      (decide (13 ∈ S))
      (decide (14 ∈ S))
      (domCond_of h 11 7 13 14 (nbr_11) (by decide) (by decide) (by decide))
      (decide (15 ∈ S))
      (domCond_of h 12 9 10 15 (nbr_12) (by decide) (by decide) (by decide))
      (decide (16 ∈ S))
      (domCond_of h 13 11 14 16 (nbr_13) (by decide) (by decide) (by decide))
      (decide (17 ∈ S))
      (domCond_of h 14 11 13 17 (nbr_14) (by decide) (by decide) (by decide))
      (decide (18 ∈ S))
      (domCond_of h 18 15 16 17 (nbr_18) (by decide) (by decide) (by decide))
      (decide (19 ∈ S))
      (domCond_of h 15 12 18 19 (nbr_15) (by decide) (by decide) (by decide))
      (domCond_of h 16 13 18 19 (nbr_16) (by decide) (by decide) (by decide))
      (domCond_of h 17 14 18 19 (nbr_17) (by decide) (by decide) (by decide))
      (domCond_of h 19 15 16 17 (nbr_19) (by decide) (by decide) (by decide))
      (by rw [hv, sum_card]; omega)

theorem card_le_of_ind (R : Finset (Fin 20)) (h : IsInducedTwoRegular H R) : R.card ≤ 12 := by
  by_contra hc
  have hv := vec_eq (fun i => decide (i ∈ R))
  exact searchInd
      (decide (0 ∈ R))
      (decide (1 ∈ R))
      (decide (2 ∈ R))
      (decide (3 ∈ R))
      (decide (4 ∈ R))
      (indCond_of h 0 2 3 4 (nbr_0) (by decide) (by decide) (by decide))
      (indCond_of h 1 2 3 4 (nbr_1) (by decide) (by decide) (by decide))
      (decide (5 ∈ R))
      (indCond_of h 2 0 1 5 (nbr_2) (by decide) (by decide) (by decide))
      (decide (6 ∈ R))
      (indCond_of h 3 0 1 6 (nbr_3) (by decide) (by decide) (by decide))
      (decide (7 ∈ R))
      (indCond_of h 4 0 1 7 (nbr_4) (by decide) (by decide) (by decide))
      (decide (8 ∈ R))
      (indCond_of h 8 5 6 7 (nbr_8) (by decide) (by decide) (by decide))
      (decide (9 ∈ R))
      (indCond_of h 5 2 8 9 (nbr_5) (by decide) (by decide) (by decide))
      (decide (10 ∈ R))
      (indCond_of h 6 3 8 10 (nbr_6) (by decide) (by decide) (by decide))
      (decide (11 ∈ R))
      (indCond_of h 7 4 8 11 (nbr_7) (by decide) (by decide) (by decide))
      (decide (12 ∈ R))
      (indCond_of h 9 5 10 12 (nbr_9) (by decide) (by decide) (by decide))
      (indCond_of h 10 6 9 12 (nbr_10) (by decide) (by decide) (by decide))
      (decide (13 ∈ R))
      (decide (14 ∈ R))
      (indCond_of h 11 7 13 14 (nbr_11) (by decide) (by decide) (by decide))
      (decide (15 ∈ R))
      (indCond_of h 12 9 10 15 (nbr_12) (by decide) (by decide) (by decide))
      (decide (16 ∈ R))
      (indCond_of h 13 11 14 16 (nbr_13) (by decide) (by decide) (by decide))
      (decide (17 ∈ R))
      (indCond_of h 14 11 13 17 (nbr_14) (by decide) (by decide) (by decide))
      (decide (18 ∈ R))
      (indCond_of h 18 15 16 17 (nbr_18) (by decide) (by decide) (by decide))
      (decide (19 ∈ R))
      (indCond_of h 15 12 18 19 (nbr_15) (by decide) (by decide) (by decide))
      (indCond_of h 16 13 18 19 (nbr_16) (by decide) (by decide) (by decide))
      (indCond_of h 17 14 18 19 (nbr_17) (by decide) (by decide) (by decide))
      (indCond_of h 19 15 16 17 (nbr_19) (by decide) (by decide) (by decide))
      (by rw [hv, sum_card]; omega)

/-- A `(1,2)`-dominating set with 13 vertices. -/
theorem S0_oneTwo : IsOneTwoDominating H {0, 1, 2, 3, 5, 9, 11, 12, 13, 14, 15, 16, 18} := by
  unfold IsOneTwoDominating; decide +kernel

/-- An induced 2-regular set with 12 vertices. -/
theorem R0_ind : IsInducedTwoRegular H {0, 1, 2, 3, 9, 10, 12, 13, 14, 16, 17, 18} := by
  unfold IsInducedTwoRegular; decide +kernel

theorem gammaOneTwo_H : gammaOneTwo H = 13 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, S0_oneTwo, rfl⟩
  · exact le_csInf ⟨13, _, S0_oneTwo, rfl⟩ fun k ⟨S, hS, hk⟩ => hk ▸ card_ge_of_oneTwo S hS

theorem cInd_H : cInd H = 12 := by
  apply le_antisymm
  · exact Finset.sup_le fun R hR => card_le_of_ind R (Finset.mem_filter.mp hR).2
  · exact Finset.le_sup (f := card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R0_ind⟩)

/-- **OT-1.** The Erveš–Tepeh conjecture is false: `H(1)` is cubic on 20 vertices with
`c_ind = 12 = 20/2 + 2` but `γ₁,₂ = 13`; it is also connected. -/
theorem not_ervesTepehConjecture : ¬ ErvesTepehConjecture := by
  intro h
  have := h 20 H H_connected H_cubic (by rw [cInd_H])
  rw [gammaOneTwo_H, cInd_H] at this
  omega

end OpenProblemsLab.OneTwoDomination

