import Lab.AlonCoupon.Basic

/-! `cc(C₄ ⊔ C₅)` by a kernel-checked fixed-point table. -/

namespace OpenProblemsLab.AlonCoupon

open Finset

/-! ## `C₄ ⊔ C₅` -/

/-- `C₄` on `0,1,2,3` and `C₅` on `4,…,8`. -/
def adjC (u v : Fin 9) : Bool :=
  [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 8), (8, 4)].any fun e =>
    (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

theorem adjC_symm : ∀ u v, adjC u v = adjC v u := by decide +kernel
theorem adjC_irrefl : ∀ u, adjC u u = false := by decide +kernel

def C45 : SimpleGraph (Fin 9) where
  Adj u v := adjC u v = true
  symm := ⟨fun u v h => by rw [adjC_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjC_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel C45.Adj := fun u v => inferInstanceAs (Decidable (adjC u v = true))

theorem C45_regular : C45.IsRegularOfDegree 2 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  revert v
  decide +kernel

/-- `E(S)` for `C₄ ⊔ C₅`, indexed by bitmask (computed by `audit/alon_coupon_check.py`). -/
def tblC : List ℚ := [mkRat 1083500084269 67212633600, mkRat 3125978711 207446400, mkRat 3125978711 207446400, mkRat 613822007 44452800, mkRat 3125978711 207446400, mkRat 3536599 240100, mkRat 613822007 44452800, mkRat 1834443 137200, mkRat 3125978711 207446400, mkRat 613822007 44452800, mkRat 3536599 240100, mkRat 1834443 137200, mkRat 613822007 44452800, mkRat 1834443 137200, mkRat 1834443 137200, mkRat 5151 400, mkRat 16175614751 1066867200, mkRat 1236560771 88905600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 1236560771 88905600, mkRat 924271 68600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 924271 68600, mkRat 230649 19600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 230649 19600, mkRat 4431 400, mkRat 16175614751 1066867200, mkRat 1236560771 88905600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 1236560771 88905600, mkRat 924271 68600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 924271 68600, mkRat 230649 19600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 230649 19600, mkRat 4431 400, mkRat 629784679 44452800, mkRat 4465397 352800, mkRat 4465397 352800, mkRat 2999 280, mkRat 4465397 352800, mkRat 59211 4900, mkRat 2999 280, mkRat 1383 140, mkRat 4465397 352800, mkRat 2999 280, mkRat 59211 4900, mkRat 1383 140, mkRat 2999 280, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 16175614751 1066867200, mkRat 1236560771 88905600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 1236560771 88905600, mkRat 924271 68600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 924271 68600, mkRat 230649 19600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 230649 19600, mkRat 4431 400, mkRat 190922413 13171200, mkRat 6146593 470400, mkRat 6146593 470400, mkRat 25189 2240, mkRat 6146593 470400, mkRat 3761 300, mkRat 25189 2240, mkRat 839 80, mkRat 6146593 470400, mkRat 25189 2240, mkRat 3761 300, mkRat 839 80, mkRat 25189 2240, mkRat 839 80, mkRat 839 80, mkRat 153 16, mkRat 629784679 44452800, mkRat 4465397 352800, mkRat 4465397 352800, mkRat 2999 280, mkRat 4465397 352800, mkRat 59211 4900, mkRat 2999 280, mkRat 1383 140, mkRat 4465397 352800, mkRat 2999 280, mkRat 59211 4900, mkRat 1383 140, mkRat 2999 280, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 2585 192, mkRat 375 32, mkRat 375 32, mkRat 75 8, mkRat 375 32, mkRat 11 1, mkRat 75 8, mkRat 33 4, mkRat 375 32, mkRat 75 8, mkRat 11 1, mkRat 33 4, mkRat 75 8, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 16175614751 1066867200, mkRat 1236560771 88905600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 1236560771 88905600, mkRat 924271 68600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 924271 68600, mkRat 230649 19600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 230649 19600, mkRat 4431 400, mkRat 190922413 13171200, mkRat 6146593 470400, mkRat 6146593 470400, mkRat 25189 2240, mkRat 6146593 470400, mkRat 3761 300, mkRat 25189 2240, mkRat 839 80, mkRat 6146593 470400, mkRat 25189 2240, mkRat 3761 300, mkRat 839 80, mkRat 25189 2240, mkRat 839 80, mkRat 839 80, mkRat 153 16, mkRat 190922413 13171200, mkRat 6146593 470400, mkRat 6146593 470400, mkRat 25189 2240, mkRat 6146593 470400, mkRat 3761 300, mkRat 25189 2240, mkRat 839 80, mkRat 6146593 470400, mkRat 25189 2240, mkRat 3761 300, mkRat 839 80, mkRat 25189 2240, mkRat 839 80, mkRat 839 80, mkRat 153 16, mkRat 942863 68600, mkRat 59211 4900, mkRat 59211 4900, mkRat 1383 140, mkRat 59211 4900, mkRat 2283 200, mkRat 1383 140, mkRat 177 20, mkRat 59211 4900, mkRat 1383 140, mkRat 2283 200, mkRat 177 20, mkRat 1383 140, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 629784679 44452800, mkRat 4465397 352800, mkRat 4465397 352800, mkRat 2999 280, mkRat 4465397 352800, mkRat 59211 4900, mkRat 2999 280, mkRat 1383 140, mkRat 4465397 352800, mkRat 2999 280, mkRat 59211 4900, mkRat 1383 140, mkRat 2999 280, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 942863 68600, mkRat 59211 4900, mkRat 59211 4900, mkRat 1383 140, mkRat 59211 4900, mkRat 2283 200, mkRat 1383 140, mkRat 177 20, mkRat 59211 4900, mkRat 1383 140, mkRat 2283 200, mkRat 177 20, mkRat 1383 140, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 2585 192, mkRat 375 32, mkRat 375 32, mkRat 75 8, mkRat 375 32, mkRat 11 1, mkRat 75 8, mkRat 33 4, mkRat 375 32, mkRat 75 8, mkRat 11 1, mkRat 33 4, mkRat 75 8, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 311 24, mkRat 11 1, mkRat 11 1, mkRat 33 4, mkRat 11 1, mkRat 81 8, mkRat 33 4, mkRat 27 4, mkRat 11 1, mkRat 33 4, mkRat 81 8, mkRat 27 4, mkRat 33 4, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 16175614751 1066867200, mkRat 1236560771 88905600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 1236560771 88905600, mkRat 924271 68600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 1236560771 88905600, mkRat 8720269 705600, mkRat 924271 68600, mkRat 230649 19600, mkRat 8720269 705600, mkRat 230649 19600, mkRat 230649 19600, mkRat 4431 400, mkRat 629784679 44452800, mkRat 4465397 352800, mkRat 4465397 352800, mkRat 2999 280, mkRat 4465397 352800, mkRat 59211 4900, mkRat 2999 280, mkRat 1383 140, mkRat 4465397 352800, mkRat 2999 280, mkRat 59211 4900, mkRat 1383 140, mkRat 2999 280, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 190922413 13171200, mkRat 6146593 470400, mkRat 6146593 470400, mkRat 25189 2240, mkRat 6146593 470400, mkRat 3761 300, mkRat 25189 2240, mkRat 839 80, mkRat 6146593 470400, mkRat 25189 2240, mkRat 3761 300, mkRat 839 80, mkRat 25189 2240, mkRat 839 80, mkRat 839 80, mkRat 153 16, mkRat 2585 192, mkRat 375 32, mkRat 375 32, mkRat 75 8, mkRat 375 32, mkRat 11 1, mkRat 75 8, mkRat 33 4, mkRat 375 32, mkRat 75 8, mkRat 11 1, mkRat 33 4, mkRat 75 8, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 190922413 13171200, mkRat 6146593 470400, mkRat 6146593 470400, mkRat 25189 2240, mkRat 6146593 470400, mkRat 3761 300, mkRat 25189 2240, mkRat 839 80, mkRat 6146593 470400, mkRat 25189 2240, mkRat 3761 300, mkRat 839 80, mkRat 25189 2240, mkRat 839 80, mkRat 839 80, mkRat 153 16, mkRat 942863 68600, mkRat 59211 4900, mkRat 59211 4900, mkRat 1383 140, mkRat 59211 4900, mkRat 2283 200, mkRat 1383 140, mkRat 177 20, mkRat 59211 4900, mkRat 1383 140, mkRat 2283 200, mkRat 177 20, mkRat 1383 140, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 942863 68600, mkRat 59211 4900, mkRat 59211 4900, mkRat 1383 140, mkRat 59211 4900, mkRat 2283 200, mkRat 1383 140, mkRat 177 20, mkRat 59211 4900, mkRat 1383 140, mkRat 2283 200, mkRat 177 20, mkRat 1383 140, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 311 24, mkRat 11 1, mkRat 11 1, mkRat 33 4, mkRat 11 1, mkRat 81 8, mkRat 33 4, mkRat 27 4, mkRat 11 1, mkRat 33 4, mkRat 81 8, mkRat 27 4, mkRat 33 4, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 629784679 44452800, mkRat 4465397 352800, mkRat 4465397 352800, mkRat 2999 280, mkRat 4465397 352800, mkRat 59211 4900, mkRat 2999 280, mkRat 1383 140, mkRat 4465397 352800, mkRat 2999 280, mkRat 59211 4900, mkRat 1383 140, mkRat 2999 280, mkRat 1383 140, mkRat 1383 140, mkRat 177 20, mkRat 2585 192, mkRat 375 32, mkRat 375 32, mkRat 75 8, mkRat 375 32, mkRat 11 1, mkRat 75 8, mkRat 33 4, mkRat 375 32, mkRat 75 8, mkRat 11 1, mkRat 33 4, mkRat 75 8, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 942863 68600, mkRat 59211 4900, mkRat 59211 4900, mkRat 1383 140, mkRat 59211 4900, mkRat 2283 200, mkRat 1383 140, mkRat 177 20, mkRat 59211 4900, mkRat 1383 140, mkRat 2283 200, mkRat 177 20, mkRat 1383 140, mkRat 177 20, mkRat 177 20, mkRat 15 2, mkRat 311 24, mkRat 11 1, mkRat 11 1, mkRat 33 4, mkRat 11 1, mkRat 81 8, mkRat 33 4, mkRat 27 4, mkRat 11 1, mkRat 33 4, mkRat 81 8, mkRat 27 4, mkRat 33 4, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 2585 192, mkRat 375 32, mkRat 375 32, mkRat 75 8, mkRat 375 32, mkRat 11 1, mkRat 75 8, mkRat 33 4, mkRat 375 32, mkRat 75 8, mkRat 11 1, mkRat 33 4, mkRat 75 8, mkRat 33 4, mkRat 33 4, mkRat 27 4, mkRat 311 24, mkRat 11 1, mkRat 11 1, mkRat 33 4, mkRat 11 1, mkRat 81 8, mkRat 33 4, mkRat 27 4, mkRat 11 1, mkRat 33 4, mkRat 81 8, mkRat 27 4, mkRat 33 4, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 311 24, mkRat 11 1, mkRat 11 1, mkRat 33 4, mkRat 11 1, mkRat 81 8, mkRat 33 4, mkRat 27 4, mkRat 11 1, mkRat 33 4, mkRat 81 8, mkRat 27 4, mkRat 33 4, mkRat 27 4, mkRat 27 4, mkRat 9 2, mkRat 99 8, mkRat 81 8, mkRat 81 8, mkRat 27 4, mkRat 81 8, mkRat 9 1, mkRat 27 4, mkRat 9 2, mkRat 81 8, mkRat 27 4, mkRat 9 1, mkRat 9 2, mkRat 27 4, mkRat 9 2, mkRat 9 2, mkRat 0 1]

def TC (S : Finset (Fin 9)) : ℚ := tblC.getD (mask S) 0

/-- The fixed-point check, split by whether `0`, `1`, `2` are covered (one kernel check each). -/
theorem TC_fixed_ttt : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∈ S → 2 ∈ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_ttf : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∈ S → 2 ∉ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_tft : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∉ S → 2 ∈ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_tff : ∀ S : Finset (Fin 9), 0 ∈ S → 1 ∉ S → 2 ∉ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_ftt : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∈ S → 2 ∈ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_ftf : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∈ S → 2 ∉ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_fft : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∉ S → 2 ∈ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed_fff : ∀ S : Finset (Fin 9), 0 ∉ S → 1 ∉ S → 2 ∉ S →
    step C45 TC S = TC S := by
  decide +kernel

theorem TC_fixed : ∀ S, step C45 TC S = TC S := by
  intro S
  by_cases h0 : (0 : Fin 9) ∈ S <;> by_cases h1 : (1 : Fin 9) ∈ S <;>
    by_cases h2 : (2 : Fin 9) ∈ S
  · exact TC_fixed_ttt S h0 h1 h2
  · exact TC_fixed_ttf S h0 h1 h2
  · exact TC_fixed_tft S h0 h1 h2
  · exact TC_fixed_tff S h0 h1 h2
  · exact TC_fixed_ftt S h0 h1 h2
  · exact TC_fixed_ftf S h0 h1 h2
  · exact TC_fixed_fft S h0 h1 h2
  · exact TC_fixed_fff S h0 h1 h2


theorem cc_C45 : cc C45 = 1083500084269 / 67212633600 := by
  rw [cc_eq_of_fixed C45 TC TC_fixed]; decide +kernel

end OpenProblemsLab.AlonCoupon
