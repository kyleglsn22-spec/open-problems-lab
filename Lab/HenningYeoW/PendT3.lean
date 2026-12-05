import Lab.HenningYeoW.PendT2

/-! Pendant-gadget template facts for line `l = 3` (split by line to bound memory). -/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

lemma pend_cover_3 : ∀ a b, GValid 3 a b → ∀ f0 ∈ gadget 3 a b, (7 : Fin 10) ∉ f0 →
    ∃ X0 ∈ (Finset.univ \ f0).powersetCard 3, ∀ e0 ∈ gadget 3 a b, e0 ≠ f0 →
      (e0 ∩ X0).Nonempty := by
  decide +kernel

lemma gadget_card7_3 : ∀ a b, GValid 3 a b → (gadget 3 a b).card = 7 := by
  decide +kernel

end OpenProblemsLab.HYW
