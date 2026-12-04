import Lab.HenningYeoW.PendT0

/-! Pendant-gadget template facts for line `l = 1` (split by line to bound memory). -/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

lemma pend_cover_1 : ∀ a b, GValid 1 a b → ∀ f0 ∈ gadget 1 a b, (7 : Fin 10) ∉ f0 →
    ∃ X0 ∈ (Finset.univ \ f0).powersetCard 3, ∀ e0 ∈ gadget 1 a b, e0 ≠ f0 →
      (e0 ∩ X0).Nonempty := by
  decide +kernel

lemma gadget_card7_1 : ∀ a b, GValid 1 a b → (gadget 1 a b).card = 7 := by
  decide +kernel

end OpenProblemsLab.HYW
