import Lab.Sportiello.CountA0
import Lab.Sportiello.CountA1
import Lab.Sportiello.CountA2
import Lab.Sportiello.CountA3
import Lab.Sportiello.CountA4
import Lab.Sportiello.CountB0Red
import Lab.Sportiello.CountB0Blue
import Lab.Sportiello.CountB1Red
import Lab.Sportiello.CountB1Blue
import Lab.Sportiello.CountB2Red
import Lab.Sportiello.CountB2Blue
import Lab.Sportiello.CountB3Red
import Lab.Sportiello.CountB3Blue
import Lab.Sportiello.CountB4Red
import Lab.Sportiello.CountB4Blue

/-!
# Assembling the pieces: `A_band = 536` and `B_band = 515`

The first value of a permutation in the band is at most 4, so the pieces above cover every branch;
the remaining branches are discharged by the kernel (the pruning test fails at once).
-/

namespace OpenProblemsLab.Sportiello

theorem pcount_succ {α : Type*} [Fintype α] (ok : List α → α → Bool) (g : List α → ℕ) (k : ℕ)
    (acc : List α) :
    pcount ok g (k + 1) acc = ∑ a : α, if ok acc a then pcount ok g k (acc ++ [a]) else 0 := rfl

/-- Splitting the top level of the `A` enumeration (stated for an abstract `P`, so that the kernel
never unfolds the enumeration while checking the split). -/
theorem split7 (P : List (Fin 7) → ℕ) (ok : Fin 7 → Bool) :
    (∑ a : Fin 7, if ok a then P ([] ++ [a]) else 0) =
      (if ok 0 then P [0] else 0) + (if ok 1 then P [1] else 0) + (if ok 2 then P [2] else 0) +
      (if ok 3 then P [3] else 0) + (if ok 4 then P [4] else 0) + (if ok 5 then P [5] else 0) +
      (if ok 6 then P [6] else 0) := by
  rw [Fin.sum_univ_seven]; rfl

/-- Splitting the top level of the `B` enumeration. -/
theorem split14 (P : List (Fin 7 × Bool) → ℕ) (ok : Fin 7 × Bool → Bool) :
    (∑ x : Fin 7 × Bool, if ok x then P ([] ++ [x]) else 0) =
      ((if ok (0, true) then P [(0, true)] else 0) + (if ok (0, false) then P [(0, false)] else 0)) +
      ((if ok (1, true) then P [(1, true)] else 0) + (if ok (1, false) then P [(1, false)] else 0)) +
      ((if ok (2, true) then P [(2, true)] else 0) + (if ok (2, false) then P [(2, false)] else 0)) +
      ((if ok (3, true) then P [(3, true)] else 0) + (if ok (3, false) then P [(3, false)] else 0)) +
      ((if ok (4, true) then P [(4, true)] else 0) + (if ok (4, false) then P [(4, false)] else 0)) +
      ((if ok (5, true) then P [(5, true)] else 0) + (if ok (5, false) then P [(5, false)] else 0)) +
      ((if ok (6, true) then P [(6, true)] else 0) + (if ok (6, false) then P [(6, false)] else 0)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_seven]; simp only [Fintype.sum_bool]; rfl

theorem pcountA_total : pcount okA gA 7 [] = 536 := by
  refine (pcount_succ okA gA 6 []).trans ?_
  refine (split7 (pcount okA gA 6) (okA [])).trans ?_
  rw [pcountA_0, pcountA_1, pcountA_2, pcountA_3, pcountA_4]
  have h5 : okA [] 5 = false := by decide
  have h6 : okA [] 6 = false := by decide
  have h0 : okA [] 0 = true := by decide
  have h1 : okA [] 1 = true := by decide
  have h2 : okA [] 2 = true := by decide
  have h3 : okA [] 3 = true := by decide
  have h4 : okA [] 4 = true := by decide
  simp only [h0, h1, h2, h3, h4, h5, h6, if_true, Bool.false_eq_true, if_false]

theorem pcountB_total : pcount okJ gJ 7 [] = 515 := by
  refine (pcount_succ okJ gJ 6 []).trans ?_
  refine (split14 (pcount okJ gJ 6) (okJ [])).trans ?_
  rw [pcountB_0_true, pcountB_0_false, pcountB_1_true, pcountB_1_false, pcountB_2_true,
    pcountB_2_false, pcountB_3_true, pcountB_3_false, pcountB_4_true, pcountB_4_false]
  have h5t : okJ [] (5, true) = false := by decide
  have h5f : okJ [] (5, false) = false := by decide
  have h6t : okJ [] (6, true) = false := by decide
  have h6f : okJ [] (6, false) = false := by decide
  have h0t : okJ [] (0, true) = true := by decide
  have h0f : okJ [] (0, false) = true := by decide
  have h1t : okJ [] (1, true) = true := by decide
  have h1f : okJ [] (1, false) = true := by decide
  have h2t : okJ [] (2, true) = true := by decide
  have h2f : okJ [] (2, false) = true := by decide
  have h3t : okJ [] (3, true) = true := by decide
  have h3f : okJ [] (3, false) = true := by decide
  have h4t : okJ [] (4, true) = true := by decide
  have h4f : okJ [] (4, false) = true := by decide
  simp only [h0t, h0f, h1t, h1f, h2t, h2f, h3t, h3f, h4t, h4f, h5t, h5f, h6t, h6f, if_true, Bool.false_eq_true, if_false]

theorem countA_band_eq : countA band = 536 := countA_band.trans pcountA_total

theorem countB_band_eq : countB band = 515 := countB_band.trans pcountB_total

end OpenProblemsLab.Sportiello
