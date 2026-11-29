

/-!
# Kernel check for Larson's matroid

`circuits` lists the 45 dependent sets of size 4 and 5 of the binary matroid in `Lab.Farber.Main`
(that their columns sum to zero mod 2 is checked in `Main.lean`). The check says: if a 9-element
set splits at most 5 of the 9 pairs `{2k, 2k+1}`, but not exactly 3, then it or its complement
contains one of these circuits. `goodB` is the same test written out on 18 Boolean variables, so the
kernel can run it on all `2^18` indicator vectors (`Check0` ... `Check7`, `decide +kernel`, no
`native_decide`). The lemmas below show by `rfl` that `goodB` agrees with the readable definitions.
-/

namespace OpenProblemsLab.Farber

/-- First element of pair `k` (0-indexed: elements `2k` and `2k+1`). -/
def pa (k : Fin 9) : Fin 18 := ⟨2 * k.1, by omega⟩
/-- Second element of pair `k`. -/
def pb (k : Fin 9) : Fin 18 := ⟨2 * k.1 + 1, by omega⟩

/-- The 45 circuits of size 4 and 5 (0-indexed elements). -/
def circuits : List (List (Fin 18)) :=
  [[0, 1, 2, 3],
    [0, 1, 4, 5],
    [2, 3, 4, 5],
    [6, 7, 8, 9],
    [6, 7, 10, 11],
    [8, 9, 10, 11],
    [12, 13, 14, 15],
    [12, 13, 16, 17],
    [14, 15, 16, 17],
    [0, 1, 12, 14, 16],
    [0, 1, 12, 15, 17],
    [0, 1, 13, 14, 17],
    [0, 1, 13, 15, 16],
    [0, 2, 4, 6, 7],
    [0, 2, 4, 8, 9],
    [0, 2, 4, 10, 11],
    [0, 3, 5, 6, 7],
    [0, 3, 5, 8, 9],
    [0, 3, 5, 10, 11],
    [1, 2, 5, 6, 7],
    [1, 2, 5, 8, 9],
    [1, 2, 5, 10, 11],
    [1, 3, 4, 6, 7],
    [1, 3, 4, 8, 9],
    [1, 3, 4, 10, 11],
    [2, 3, 12, 14, 16],
    [2, 3, 12, 15, 17],
    [2, 3, 13, 14, 17],
    [2, 3, 13, 15, 16],
    [4, 5, 12, 14, 16],
    [4, 5, 12, 15, 17],
    [4, 5, 13, 14, 17],
    [4, 5, 13, 15, 16],
    [6, 8, 10, 12, 13],
    [6, 8, 10, 14, 15],
    [6, 8, 10, 16, 17],
    [6, 9, 11, 12, 13],
    [6, 9, 11, 14, 15],
    [6, 9, 11, 16, 17],
    [7, 8, 11, 12, 13],
    [7, 8, 11, 14, 15],
    [7, 8, 11, 16, 17],
    [7, 9, 10, 12, 13],
    [7, 9, 10, 14, 15],
    [7, 9, 10, 16, 17]]

/-- Number of elements of an indicator vector, written out. -/
def cntE (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool) : Nat :=
  b0.toNat + (b1.toNat + (b2.toNat + (b3.toNat + (b4.toNat + (b5.toNat + (b6.toNat + (b7.toNat + (b8.toNat + (b9.toNat + (b10.toNat + (b11.toNat + (b12.toNat + (b13.toNat + (b14.toNat + (b15.toNat + (b16.toNat + (b17.toNat + 0)))))))))))))))))

/-- Number of pairs `{2k, 2k+1}` split by an indicator vector, written out. -/
def sE (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool) : Nat :=
  (b0 != b1).toNat + ((b2 != b3).toNat + ((b4 != b5).toNat + ((b6 != b7).toNat + ((b8 != b9).toNat + ((b10 != b11).toNat + ((b12 != b13).toNat + ((b14 != b15).toNat + ((b16 != b17).toNat + 0))))))))

/-- Some circuit lies inside the set or inside its complement, written out. -/
def circE (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool) : Bool :=
  ((b0 && (b1 && (b2 && (b3 && true)))) || (!b0 && (!b1 && (!b2 && (!b3 && true)))))
    || (((b0 && (b1 && (b4 && (b5 && true)))) || (!b0 && (!b1 && (!b4 && (!b5 && true)))))
    || (((b2 && (b3 && (b4 && (b5 && true)))) || (!b2 && (!b3 && (!b4 && (!b5 && true)))))
    || (((b6 && (b7 && (b8 && (b9 && true)))) || (!b6 && (!b7 && (!b8 && (!b9 && true)))))
    || (((b6 && (b7 && (b10 && (b11 && true)))) || (!b6 && (!b7 && (!b10 && (!b11 && true)))))
    || (((b8 && (b9 && (b10 && (b11 && true)))) || (!b8 && (!b9 && (!b10 && (!b11 && true)))))
    || (((b12 && (b13 && (b14 && (b15 && true)))) || (!b12 && (!b13 && (!b14 && (!b15 && true)))))
    || (((b12 && (b13 && (b16 && (b17 && true)))) || (!b12 && (!b13 && (!b16 && (!b17 && true)))))
    || (((b14 && (b15 && (b16 && (b17 && true)))) || (!b14 && (!b15 && (!b16 && (!b17 && true)))))
    || (((b0 && (b1 && (b12 && (b14 && (b16 && true))))) || (!b0 && (!b1 && (!b12 && (!b14 && (!b16 && true))))))
    || (((b0 && (b1 && (b12 && (b15 && (b17 && true))))) || (!b0 && (!b1 && (!b12 && (!b15 && (!b17 && true))))))
    || (((b0 && (b1 && (b13 && (b14 && (b17 && true))))) || (!b0 && (!b1 && (!b13 && (!b14 && (!b17 && true))))))
    || (((b0 && (b1 && (b13 && (b15 && (b16 && true))))) || (!b0 && (!b1 && (!b13 && (!b15 && (!b16 && true))))))
    || (((b0 && (b2 && (b4 && (b6 && (b7 && true))))) || (!b0 && (!b2 && (!b4 && (!b6 && (!b7 && true))))))
    || (((b0 && (b2 && (b4 && (b8 && (b9 && true))))) || (!b0 && (!b2 && (!b4 && (!b8 && (!b9 && true))))))
    || (((b0 && (b2 && (b4 && (b10 && (b11 && true))))) || (!b0 && (!b2 && (!b4 && (!b10 && (!b11 && true))))))
    || (((b0 && (b3 && (b5 && (b6 && (b7 && true))))) || (!b0 && (!b3 && (!b5 && (!b6 && (!b7 && true))))))
    || (((b0 && (b3 && (b5 && (b8 && (b9 && true))))) || (!b0 && (!b3 && (!b5 && (!b8 && (!b9 && true))))))
    || (((b0 && (b3 && (b5 && (b10 && (b11 && true))))) || (!b0 && (!b3 && (!b5 && (!b10 && (!b11 && true))))))
    || (((b1 && (b2 && (b5 && (b6 && (b7 && true))))) || (!b1 && (!b2 && (!b5 && (!b6 && (!b7 && true))))))
    || (((b1 && (b2 && (b5 && (b8 && (b9 && true))))) || (!b1 && (!b2 && (!b5 && (!b8 && (!b9 && true))))))
    || (((b1 && (b2 && (b5 && (b10 && (b11 && true))))) || (!b1 && (!b2 && (!b5 && (!b10 && (!b11 && true))))))
    || (((b1 && (b3 && (b4 && (b6 && (b7 && true))))) || (!b1 && (!b3 && (!b4 && (!b6 && (!b7 && true))))))
    || (((b1 && (b3 && (b4 && (b8 && (b9 && true))))) || (!b1 && (!b3 && (!b4 && (!b8 && (!b9 && true))))))
    || (((b1 && (b3 && (b4 && (b10 && (b11 && true))))) || (!b1 && (!b3 && (!b4 && (!b10 && (!b11 && true))))))
    || (((b2 && (b3 && (b12 && (b14 && (b16 && true))))) || (!b2 && (!b3 && (!b12 && (!b14 && (!b16 && true))))))
    || (((b2 && (b3 && (b12 && (b15 && (b17 && true))))) || (!b2 && (!b3 && (!b12 && (!b15 && (!b17 && true))))))
    || (((b2 && (b3 && (b13 && (b14 && (b17 && true))))) || (!b2 && (!b3 && (!b13 && (!b14 && (!b17 && true))))))
    || (((b2 && (b3 && (b13 && (b15 && (b16 && true))))) || (!b2 && (!b3 && (!b13 && (!b15 && (!b16 && true))))))
    || (((b4 && (b5 && (b12 && (b14 && (b16 && true))))) || (!b4 && (!b5 && (!b12 && (!b14 && (!b16 && true))))))
    || (((b4 && (b5 && (b12 && (b15 && (b17 && true))))) || (!b4 && (!b5 && (!b12 && (!b15 && (!b17 && true))))))
    || (((b4 && (b5 && (b13 && (b14 && (b17 && true))))) || (!b4 && (!b5 && (!b13 && (!b14 && (!b17 && true))))))
    || (((b4 && (b5 && (b13 && (b15 && (b16 && true))))) || (!b4 && (!b5 && (!b13 && (!b15 && (!b16 && true))))))
    || (((b6 && (b8 && (b10 && (b12 && (b13 && true))))) || (!b6 && (!b8 && (!b10 && (!b12 && (!b13 && true))))))
    || (((b6 && (b8 && (b10 && (b14 && (b15 && true))))) || (!b6 && (!b8 && (!b10 && (!b14 && (!b15 && true))))))
    || (((b6 && (b8 && (b10 && (b16 && (b17 && true))))) || (!b6 && (!b8 && (!b10 && (!b16 && (!b17 && true))))))
    || (((b6 && (b9 && (b11 && (b12 && (b13 && true))))) || (!b6 && (!b9 && (!b11 && (!b12 && (!b13 && true))))))
    || (((b6 && (b9 && (b11 && (b14 && (b15 && true))))) || (!b6 && (!b9 && (!b11 && (!b14 && (!b15 && true))))))
    || (((b6 && (b9 && (b11 && (b16 && (b17 && true))))) || (!b6 && (!b9 && (!b11 && (!b16 && (!b17 && true))))))
    || (((b7 && (b8 && (b11 && (b12 && (b13 && true))))) || (!b7 && (!b8 && (!b11 && (!b12 && (!b13 && true))))))
    || (((b7 && (b8 && (b11 && (b14 && (b15 && true))))) || (!b7 && (!b8 && (!b11 && (!b14 && (!b15 && true))))))
    || (((b7 && (b8 && (b11 && (b16 && (b17 && true))))) || (!b7 && (!b8 && (!b11 && (!b16 && (!b17 && true))))))
    || (((b7 && (b9 && (b10 && (b12 && (b13 && true))))) || (!b7 && (!b9 && (!b10 && (!b12 && (!b13 && true))))))
    || (((b7 && (b9 && (b10 && (b14 && (b15 && true))))) || (!b7 && (!b9 && (!b10 && (!b14 && (!b15 && true))))))
    || (((b7 && (b9 && (b10 && (b16 && (b17 && true))))) || (!b7 && (!b9 && (!b10 && (!b16 && (!b17 && true))))))
    || false))))))))))))))))))))))))))))))))))))))))))))

/-- The test run by the kernel on every indicator vector. -/
def goodB (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : Bool) : Bool :=
  !(cntE b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 == 9 && decide (sE b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 ≤ 5) && sE b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 != 3) ||
    circE b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17

/-- Applying the written-out formulas to an indicator function. -/
abbrev on18 {β : Type} (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → β) (b : Fin 18 → Bool) : β :=
  f (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) (b 15) (b 16) (b 17)

theorem cntE_eq (b : Fin 18 → Bool) :
    on18 cntE b = ((List.finRange 18).map fun i => (b i).toNat).sum := by
  rfl

theorem sE_eq (b : Fin 18 → Bool) :
    on18 sE b = ((List.finRange 9).map fun k => (b (pa k) != b (pb k)).toNat).sum := by
  rfl

theorem circE_eq (b : Fin 18 → Bool) :
    on18 circE b = circuits.any (fun C => C.all b || C.all (fun i => !b i)) := by
  rfl

end OpenProblemsLab.Farber
