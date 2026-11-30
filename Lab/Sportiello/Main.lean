import Lab.Sportiello.Count

/-!
# SP-1: Sportiello's conjecture on coloured permutations is false

Ferudun (zenodo 10.5281/zenodo.23006715, eulersolve OWR-16164-019, Sept 2026) disproved Sportiello's
conjecture `B_λ ≥ A_λ` (Oberwolfach Reports 15 (2018), p. 1456) with the band
`λ = {(x, y) ∈ [7]^2 : -3 ≤ y - x ≤ 4}`: it is digitally convex, `A_λ = 536` and `B_λ = 515`.
All three facts are checked here from the definitions in `Defs.lean` (kernel evaluation through the
verified pruned enumerator of `Enum.lean`).
-/

namespace OpenProblemsLab.Sportiello

/-- Sportiello's conjecture is false: the band has `A = 536 > 515 = B`. -/
theorem not_sportielloConjecture : ¬ SportielloConjecture := fun h => by
  have := h 7 band band_digitallyConvex band_meetsAllLines
  rw [countA_band_eq, countB_band_eq] at this
  exact absurd this (by decide)

end OpenProblemsLab.Sportiello
