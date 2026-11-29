import Lab.Hayashi.Basic

/-!
# HQ-1: kernel checks on the action of the first 12 generators on `E`
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

/-- The generators permute `E` as recorded in `gentab`. -/
theorem gen_act_lo : ∀ j : Fin 12, ∀ t : Fin 12,
    act (gA (Fin.castAdd 12 j)) (E t) = E (perm (gentab (Fin.castAdd 12 j)) t) := by
  decide +kernel

end OpenProblemsLab.Hayashi
