import Lab.Hayashi.GenActLo

/-!
# HQ-1: kernel checks on the action of the inverse generators on `E`
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

/-- The inverse generators permute `E` as recorded in `gentab`. -/
theorem gen_act_hi : ∀ j : Fin 12, ∀ t : Fin 12,
    act (gA (Fin.natAdd 12 j)) (E t) = E (perm (gentab (Fin.natAdd 12 j)) t) := by
  decide +kernel

/-- Each generator (or inverse) permutes `E` as recorded in `gentab`. -/
theorem gen_act (j : Fin 24) (t : Fin 12) : act (gA j) (E t) = E (perm (gentab j) t) := by
  have hj : (∃ i : Fin 12, j = Fin.castAdd 12 i) ∨ ∃ i : Fin 12, j = Fin.natAdd 12 i := by
    rcases j with ⟨v, hv⟩
    by_cases h : v < 12
    · exact Or.inl ⟨⟨v, h⟩, rfl⟩
    · exact Or.inr ⟨⟨v - 12, by omega⟩, Fin.ext (by simp only [Fin.natAdd]; omega)⟩
  rcases hj with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [gen_act_lo i t, gen_act_hi i t]

/-- The permutation table is closed under composition. -/
theorem perm_mul : ∀ i j : Fin 18, ∀ t : Fin 12, perm (mtab i j) t = perm i (perm j t) := by
  decide +kernel

theorem perm_zero : ∀ t : Fin 12, perm 0 t = t := by decide +kernel

theorem mexp_mem : ∀ i : Fin 18, mexp i ∈ ({210, 140, 84, 60} : Finset ℕ) := by decide +kernel

end OpenProblemsLab.Hayashi
