import Lab.Sportiello.Enum
import Lab.Sportiello.Convex

/-!
# Reducing `A_band` and `B_band` to pruned kernel enumerations

Boolean versions of the definitions, the reduction from permutations to functions, and from sums
over functions to the pruned enumerator `pcount` of `Enum.lean`.
-/

namespace OpenProblemsLab.Sportiello

open Finset

/-- Band test on natural numbers. -/
def bandN (i y : ℕ) : Bool := i ≤ y + 3 && y ≤ i + 4

def injB (f : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all fun a => (List.finRange 7).all fun b => f a != f b || a == b

def shapeB (f : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).all fun i => bandN i (f i)

def has123B (f : Fin 7 → Fin 7) : Bool :=
  (List.finRange 7).any fun a => (List.finRange 7).any fun b => (a < b && f a < f b) &&
    (List.finRange 7).any fun c => b < c && f b < f c && bandN c (f a) && bandN a (f c)

def redB (f : Fin 7 → Fin 7) (col : Fin 7 → Bool) : Bool :=
  (List.finRange 7).any fun a => (List.finRange 7).any fun b =>
    a < b && f a < f b && (col a && col b && bandN a (f b))

def blueB (f : Fin 7 → Fin 7) (col : Fin 7 → Bool) : Bool :=
  (List.finRange 7).any fun a => (List.finRange 7).any fun b =>
    a < b && f a < f b && (!col a && !col b && bandN b (f a))

theorem mem_band' (x y : Fin 7) : (x, y) ∈ band ↔ bandN x y = true := by
  simp [band, bandN]

theorem injB_iff (f : Fin 7 → Fin 7) : injB f = true ↔ Function.Injective f := by
  simp only [injB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Function.Injective]
  exact forall₂_congr fun a b => by tauto

theorem shapeB_iff (f : Fin 7 → Fin 7) : shapeB f = true ↔ InShape band f := by
  simp [shapeB, InShape, mem_band']

theorem has123B_iff (f : Fin 7 → Fin 7) : has123B f = true ↔ Has123 band f := by
  simp only [has123B, Has123, mem_band', List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, ⟨hab, hf⟩, c, ⟨⟨⟨hbc, hf2⟩, h1⟩, h2⟩⟩
    exact ⟨a, b, c, hab, hbc, hf, hf2, h1, h2⟩
  · rintro ⟨a, b, c, hab, hbc, hf, hf2, h1, h2⟩
    exact ⟨a, b, ⟨hab, hf⟩, c, ⟨⟨⟨hbc, hf2⟩, h1⟩, h2⟩⟩

theorem redB_iff (f : Fin 7 → Fin 7) (c : Fin 7 → Bool) : redB f c = true ↔ HasRedPair band f c := by
  simp [redB, HasRedPair, mem_band', and_assoc]

theorem blueB_iff (f : Fin 7 → Fin 7) (c : Fin 7 → Bool) :
    blueB f c = true ↔ HasBluePair band f c := by
  simp [blueB, HasBluePair, mem_band', and_assoc]

/-- Read a list as a function on `Fin 7`. -/
def fL (L : List (Fin 7)) : Fin 7 → Fin 7 := fun i => L.getD i 0

theorem fL_ofFn (f : Fin 7 → Fin 7) : fL (List.ofFn f) = f := by
  funext i
  rw [fL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
  rfl

/-- The pruning test for extending the prefix `acc` by `a`: room left, `a` in the band at
position `acc.length`, and `a` not used yet. -/
def okP (acc : List (Fin 7)) (a : Fin 7) : Bool :=
  decide (acc.length < 7) && bandN acc.length a && !acc.contains a

/-- Any list of length 7 whose function is injective and in the band passes `okP` at every step. -/
theorem okP_of (acc l : List (Fin 7)) (a : Fin 7) (hlen : (acc ++ a :: l).length = 7)
    (hinj : injB (fL (acc ++ a :: l)) = true) (hsh : shapeB (fL (acc ++ a :: l)) = true) :
    okP acc a = true := by
  set L := acc ++ a :: l with hL
  have hLeq : L = List.ofFn (fL L) := by
    apply List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
    simp only [fL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have hnd : L.Nodup := by
    rw [hLeq, List.nodup_ofFn]; exact (injB_iff _).1 hinj
  have hi7 : acc.length < 7 := by simp [L] at hlen; omega
  have h1 : a = fL L ⟨acc.length, hi7⟩ := by
    simp [fL, L, List.getD_eq_getElem?_getD]
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨hi7, ?_⟩, ?_⟩
  · rw [h1]; exact (mem_band' _ _).1 ((shapeB_iff _).1 hsh ⟨acc.length, hi7⟩)
  · rw [Bool.eq_false_iff]; intro hc
    have ha : a ∈ acc := by simpa using hc
    exact (List.nodup_append.1 hnd).2.2 a ha a (by simp) rfl

end OpenProblemsLab.Sportiello
