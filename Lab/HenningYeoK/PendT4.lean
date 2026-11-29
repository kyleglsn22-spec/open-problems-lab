import Lab.HenningYeoK.PendT3

/-! Pendant-gadget template facts for line `l = 4` (split by line to bound memory). -/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

lemma pend_cover_4 : ∀ a b, GValid 4 a b → ∀ f0 ∈ gadget 4 a b, (7 : Fin 10) ∉ f0 →
    ∃ X0 ∈ (Finset.univ \ f0).powersetCard 3, ∀ e0 ∈ gadget 4 a b, e0 ≠ f0 →
      (e0 ∩ X0).Nonempty := by
  decide +kernel

lemma gadget_card7_4 : ∀ a b, GValid 4 a b → (gadget 4 a b).card = 7 := by
  decide +kernel

end OpenProblemsLab.HYK
