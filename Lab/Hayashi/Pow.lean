import Lab.Hayashi.GenAct

/-!
# HQ-1: kernel checks on powers of `c₀`
-/

namespace OpenProblemsLab.Hayashi

open Equiv

set_option maxRecDepth 100000

theorem pow210 : val4 (c0 ^ 210) = E 0 := by decide +kernel
theorem pow140 : val4 (c0 ^ 140) = E 3 := by decide +kernel
theorem pow84 : val4 (c0 ^ 84) = E 6 := by decide +kernel
theorem pow60 : val4 (c0 ^ 60) = E 9 := by decide +kernel

/-- `c₀ ^ mexp i` is the element `E (pidx i)`. -/
theorem pow_mexp (i : Fin 18) : val4 (c0 ^ mexp i) = E (pidx i) := by
  have h : ∀ i : Fin 18, (mexp i = 210 ∧ pidx i = 0) ∨ (mexp i = 140 ∧ pidx i = 3) ∨
      (mexp i = 84 ∧ pidx i = 6) ∨ (mexp i = 60 ∧ pidx i = 9) := by decide +kernel
  rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exacts [pow210, pow140, pow84, pow60]

/-- The image of `c₀ ^ mexp i` under the `i`-th permutation commutes with `c₀`. -/
theorem comm_c0 : ∀ i : Fin 18,
    E (perm i (pidx i)) * val4 c0 = val4 c0 * E (perm i (pidx i)) := by
  decide +kernel

end OpenProblemsLab.Hayashi
