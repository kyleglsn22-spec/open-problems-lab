import Lab.OneTwoDomination.Search12

/-! Part of claim OT-1, see `Lab/OneTwoDomination/Basic.lean`. -/

namespace OpenProblemsLab.OneTwoDomination

open SimpleGraph Finset

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- No induced 2-regular set of `H(1)` has at least 13 vertices (nested search). -/
theorem searchInd :
    ∀ b0 : Bool,
    ∀ b1 : Bool,
    ∀ b2 : Bool,
    ∀ b3 : Bool,
    ∀ b4 : Bool,
    IndCond b0 b2 b3 b4 →
    IndCond b1 b2 b3 b4 →
    ∀ b5 : Bool,
    IndCond b2 b0 b1 b5 →
    ∀ b6 : Bool,
    IndCond b3 b0 b1 b6 →
    ∀ b7 : Bool,
    IndCond b4 b0 b1 b7 →
    ∀ b8 : Bool,
    IndCond b8 b5 b6 b7 →
    ∀ b9 : Bool,
    IndCond b5 b2 b8 b9 →
    ∀ b10 : Bool,
    IndCond b6 b3 b8 b10 →
    ∀ b11 : Bool,
    IndCond b7 b4 b8 b11 →
    ∀ b12 : Bool,
    IndCond b9 b5 b10 b12 →
    IndCond b10 b6 b9 b12 →
    ∀ b13 : Bool,
    ∀ b14 : Bool,
    IndCond b11 b7 b13 b14 →
    ∀ b15 : Bool,
    IndCond b12 b9 b10 b15 →
    ∀ b16 : Bool,
    IndCond b13 b11 b14 b16 →
    ∀ b17 : Bool,
    IndCond b14 b11 b13 b17 →
    ∀ b18 : Bool,
    IndCond b18 b15 b16 b17 →
    ∀ b19 : Bool,
    IndCond b15 b12 b18 b19 →
    IndCond b16 b13 b18 b19 →
    IndCond b17 b14 b18 b19 →
    IndCond b19 b15 b16 b17 →
    13 ≤ ∑ i : Fin 20, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] i).toNat →
    False := by
  decide +kernel


end OpenProblemsLab.OneTwoDomination
