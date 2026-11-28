import Lab.OneTwoDomination.Search12TTTT

/-! Part of claim OT-1, see `Lab/OneTwoDomination/Basic.lean`. -/

namespace OpenProblemsLab.OneTwoDomination

open SimpleGraph Finset

/-- Case split for `search12`, case `a1, a2 ∈ S` and `u01 ∈ S` is `true`. -/
theorem search12_TTT :
    ∀ b3 : Bool,
    ∀ b4 : Bool,
    DomCond true true b3 b4 →
    DomCond true true b3 b4 →
    ∀ b5 : Bool,
    DomCond true true true b5 →
    ∀ b6 : Bool,
    DomCond b3 true true b6 →
    ∀ b7 : Bool,
    DomCond b4 true true b7 →
    ∀ b8 : Bool,
    DomCond b8 b5 b6 b7 →
    ∀ b9 : Bool,
    DomCond b5 true b8 b9 →
    ∀ b10 : Bool,
    DomCond b6 b3 b8 b10 →
    ∀ b11 : Bool,
    DomCond b7 b4 b8 b11 →
    ∀ b12 : Bool,
    DomCond b9 b5 b10 b12 →
    DomCond b10 b6 b9 b12 →
    ∀ b13 : Bool,
    ∀ b14 : Bool,
    DomCond b11 b7 b13 b14 →
    ∀ b15 : Bool,
    DomCond b12 b9 b10 b15 →
    ∀ b16 : Bool,
    DomCond b13 b11 b14 b16 →
    ∀ b17 : Bool,
    DomCond b14 b11 b13 b17 →
    ∀ b18 : Bool,
    DomCond b18 b15 b16 b17 →
    ∀ b19 : Bool,
    DomCond b15 b12 b18 b19 →
    DomCond b16 b13 b18 b19 →
    DomCond b17 b14 b18 b19 →
    DomCond b19 b15 b16 b17 →
    ∑ i : Fin 20, (![true, true, true, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19] i).toNat ≤ 12 →
    False := by
  intro b3
  cases b3
  · exact search12_TTTF
  · exact search12_TTTT

end OpenProblemsLab.OneTwoDomination
