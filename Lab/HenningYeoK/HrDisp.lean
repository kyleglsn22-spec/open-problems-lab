import Lab.HenningYeoK.HrB4

/-! Claim 4.6 failing sub-case: dispatch a configuration to its checked bitmask table. -/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

open Bit

lemma hr_tab10 {k l : Fin 5} (hk : k = 3 ∨ k = 4) {A₁ A₂ pos : Finset (Fin 10)}
    (hA₁ : A₁ ∈ ((F7L l).image emb7).powersetCard 2) (hA₂ : A₂ ∈ ((F7L l).image emb7).powersetCard 2)
    (hpos : pos ∈ ((Mp k).image emb7).powerset) (hv : HrValid10 k l A₁ A₂ pos) :
    ∃ Q X₀, LocalCheck (hrL emb7 7 8 9 l A₁ A₂) pos pos Q X₀ := by
  obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.1 hA₁
  obtain ⟨hs2, hc2⟩ := Finset.mem_powersetCard.1 hA₂
  have hp := Finset.mem_powerset.1 hpos
  have hval := valid10_of hc1 hc2 hv
  have hlk := hv.2.2.1
  rw [← hrLm_dec10] at hs1 hs2
  rw [Mp_eq, ← hrLm_dec10] at hp
  have h789 : dec 10 896 = {7, 8, 9} := by decide
  have h8 : dec 10 256 = {8} := by decide
  have h9 : dec 10 512 = {9} := by decide
  rcases hk with rfl | rfl <;> fin_cases l
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 0 hrA_3_0_10 hrP_3_0_10 hrT_3_0_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 1 hrA_3_1_10 hrP_3_1_10 hrT_3_1_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 2 hrA_3_2_10 hrP_3_2_10 hrT_3_2_10_ok hs1 hs2 hp hval
  · exact absurd rfl hlk
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 4 hrA_3_4_10 hrP_3_4_10 hrT_3_4_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 0 hrA_4_0_10 hrP_4_0_10 hrT_4_0_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 1 hrA_4_1_10 hrP_4_1_10 hrT_4_1_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 2 hrA_4_2_10 hrP_4_2_10 hrT_4_2_10_ok hs1 hs2 hp hval
  · exact hr_gen emb7 7 8 9 hrLm_dec10 h789 h8 h9 3 hrA_4_3_10 hrP_4_3_10 hrT_4_3_10_ok hs1 hs2 hp hval
  · exact absurd rfl hlk

lemma hr_tab11 {k l : Fin 5} (hk : k = 3 ∨ k = 4) {A₁ A₂ pos : Finset (Fin 11)}
    (hA₁ : A₁ ∈ (insert 10 ((F7L l).image emb11)).powersetCard 2)
    (hA₂ : A₂ ∈ (insert 10 ((F7L l).image emb11)).powersetCard 2)
    (hpos : pos ∈ (insert 10 ((Mp k).image emb11)).powerset) (hv : HrValid11 k l A₁ A₂ pos) :
    ∃ Q X₀, LocalCheck (hrL emb11 7 8 9 l A₁ A₂) pos pos Q X₀ := by
  obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.1 hA₁
  obtain ⟨hs2, hc2⟩ := Finset.mem_powersetCard.1 hA₂
  have hp := Finset.mem_powerset.1 hpos
  have hval := valid11_of hc1 hc2 hv
  have h10 : dec 11 1024 = {10} := by decide
  rw [← hrLm_dec11, ← dec_lor_single h10] at hs1 hs2
  rw [Mp_eq, ← hrLm_dec11, ← dec_lor_single h10] at hp
  have h789 : dec 11 896 = {7, 8, 9} := by decide
  have h8 : dec 11 256 = {8} := by decide
  have h9 : dec 11 512 = {9} := by decide
  rcases hk with rfl | rfl <;> fin_cases l
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 0 hrA_3_0_11 hrP_3_0_11 hrT_3_0_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 1 hrA_3_1_11 hrP_3_1_11 hrT_3_1_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 2 hrA_3_2_11 hrP_3_2_11 hrT_3_2_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 3 hrA_3_3_11 hrP_3_3_11 hrT_3_3_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 4 hrA_3_4_11 hrP_3_4_11 hrT_3_4_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 0 hrA_4_0_11 hrP_4_0_11 hrT_4_0_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 1 hrA_4_1_11 hrP_4_1_11 hrT_4_1_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 2 hrA_4_2_11 hrP_4_2_11 hrT_4_2_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 3 hrA_4_3_11 hrP_4_3_11 hrT_4_3_11_ok hs1 hs2 hp hval
  · exact hr_gen emb11 7 8 9 hrLm_dec11 h789 h8 h9 4 hrA_4_4_11 hrP_4_4_11 hrT_4_4_11_ok hs1 hs2 hp hval

end OpenProblemsLab.HYK
