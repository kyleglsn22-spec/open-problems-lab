import Lab.AlonCoupon.C45

/-! `cc(3K₃)` by a kernel-checked fixed-point table. -/

namespace OpenProblemsLab.AlonCoupon

open Finset

/-! ## `3K₃` -/

/-- `E(S)` for `3K₃`, indexed by bitmask. -/
def tblK : List ℚ := [mkRat 11167019 705600, mkRat 10461419 705600, mkRat 10461419 705600, mkRat 223221 15680, mkRat 10461419 705600, mkRat 223221 15680, mkRat 223221 15680, mkRat 1383 100, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 1383 100, mkRat 1233 100, mkRat 1233 100, mkRat 1131 100, mkRat 1233 100, mkRat 1131 100, mkRat 1131 100, mkRat 21 2, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 10461419 705600, mkRat 400469 29400, mkRat 400469 29400, mkRat 252279 19600, mkRat 400469 29400, mkRat 252279 19600, mkRat 252279 19600, mkRat 1233 100, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 400469 29400, mkRat 1697 140, mkRat 1697 140, mkRat 1557 140, mkRat 1697 140, mkRat 1557 140, mkRat 1557 140, mkRat 207 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 223221 15680, mkRat 252279 19600, mkRat 252279 19600, mkRat 58713 4900, mkRat 252279 19600, mkRat 58713 4900, mkRat 58713 4900, mkRat 1131 100, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 252279 19600, mkRat 1557 140, mkRat 1557 140, mkRat 1383 140, mkRat 1557 140, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 58713 4900, mkRat 1383 140, mkRat 1383 140, mkRat 33 4, mkRat 1383 140, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 1383 100, mkRat 1233 100, mkRat 1233 100, mkRat 1131 100, mkRat 1233 100, mkRat 1131 100, mkRat 1131 100, mkRat 21 2, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 1233 100, mkRat 207 20, mkRat 207 20, mkRat 177 20, mkRat 207 20, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 1131 100, mkRat 177 20, mkRat 177 20, mkRat 27 4, mkRat 177 20, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 21 2, mkRat 15 2, mkRat 15 2, mkRat 9 2, mkRat 15 2, mkRat 9 2, mkRat 9 2, mkRat 0 1]

def TK (S : Finset (Fin 9)) : ℚ := tblK.getD (mask S) 0

/-- The fixed-point check, split by whether `0`, `1`, `2` are covered (one kernel check each). -/
theorem TK_fixed_ttt : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∈ S → 2 ∈ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_ttf : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∈ S → 2 ∉ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_tft : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∉ S → 2 ∈ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_tff : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∉ S → 2 ∉ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_ftt : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∈ S → 2 ∈ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_ftf : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∈ S → 2 ∉ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_fft : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∉ S → 2 ∈ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed_fff : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∉ S → 2 ∉ S →
    step (cliqueUnion 9 2) TK S = TK S := by
  decide +kernel

theorem TK_fixed : ∀ S, step (cliqueUnion 9 2) TK S = TK S := by
  intro S
  by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h1 : (1 : Fin 9) ∈ S <;>
    by_cases h2 : (2 : Fin 9) ∈ S
  · exact TK_fixed_ttt S h0 h1 h2
  · exact TK_fixed_ttf S h0 h1 h2
  · exact TK_fixed_tft S h0 h1 h2
  · exact TK_fixed_tff S h0 h1 h2
  · exact TK_fixed_ftt S h0 h1 h2
  · exact TK_fixed_ftf S h0 h1 h2
  · exact TK_fixed_fft S h0 h1 h2
  · exact TK_fixed_fff S h0 h1 h2


theorem cc_3K3 : cc (cliqueUnion 9 2) = 11167019 / 705600 := by
  rw [cc_eq_of_fixed _ TK TK_fixed]; decide +kernel

end OpenProblemsLab.AlonCoupon
