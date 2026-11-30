import Lab.Sportiello.Defs

/-!
# Ferudun's band is a digitally convex shape of side 7

For every two cells `p, q` of the band we give an explicit greedy staircase path (`stair`) that uses
only the two directions pointing from `p` towards `q`, and the kernel checks it.
-/

namespace OpenProblemsLab.Sportiello

open Finset

variable {n : ℕ}

instance decStep : ∀ (d : Dir) (a b : Fin n × Fin n), Decidable (d.Step a b)
  | .E, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .W, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .S, _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .N, _, _ => inferInstanceAs (Decidable (_ ∧ _))

instance decIsPath (lam : Finset (Fin n × Fin n)) (D : Finset Dir) :
    DecidablePred (IsPath lam D)
  | [] => isTrue trivial
  | [a] => inferInstanceAs (Decidable (a ∈ lam))
  | a :: b :: l =>
    have := decIsPath lam D (b :: l)
    inferInstanceAs (Decidable (a ∈ lam ∧ (∃ d ∈ D, d.Step a b) ∧ IsPath lam D (b :: l)))

/-- Band membership as a Boolean test. -/
def inBand (c : Fin 7 × Fin 7) : Bool := c.1.val ≤ c.2.val + 3 && c.2.val ≤ c.1.val + 4

theorem mem_band (c : Fin 7 × Fin 7) : c ∈ band ↔ inBand c = true := by
  simp [band, inBand]

/-- `IsPath band` with the Boolean membership test. -/
def pathOK (D : Finset Dir) : List (Fin 7 × Fin 7) → Bool
  | [] => true
  | [a] => inBand a
  | a :: b :: l => inBand a && decide (∃ d ∈ D, d.Step a b) && pathOK D (b :: l)

theorem isPath_of_pathOK (D : Finset Dir) : ∀ l, pathOK D l = true → IsPath band D l
  | [] => fun _ => trivial
  | [a] => fun h => (mem_band a).2 h
  | a :: b :: l => fun h => by
    simp only [pathOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨(mem_band a).2 h.1.1, h.1.2, isPath_of_pathOK D (b :: l) h.2⟩

/-- One greedy step from `p` towards `q`: horizontally if that stays in the band, else vertically. -/
def next (p q : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  let h : Fin 7 × Fin 7 := (if p.1 < q.1 then p.1 + 1 else p.1 - 1, p.2)
  let v : Fin 7 × Fin 7 := (p.1, if p.2 < q.2 then p.2 + 1 else p.2 - 1)
  if p.1 ≠ q.1 ∧ (inBand h = true ∨ p.2 = q.2) then h else v

/-- The greedy path from `p` to `q` (with fuel `k`). -/
def stair : ℕ → Fin 7 × Fin 7 → Fin 7 × Fin 7 → List (Fin 7 × Fin 7)
  | 0, p, _ => [p]
  | k + 1, p, q => if p = q then [p] else p :: stair k (next p q) q

/-- The two directions pointing from `p` towards `q`. -/
def dirs (p q : Fin 7 × Fin 7) : Finset Dir :=
  {if p.1 ≤ q.1 then .E else .W, if p.2 ≤ q.2 then .S else .N}

set_option maxRecDepth 100000 in
theorem stair_ok : ∀ p q : Fin 7 × Fin 7, inBand p = true → inBand q = true →
    (dirs p q).card ≤ 2 ∧ (stair 12 p q).head? = some p ∧ (stair 12 p q).getLast? = some q ∧
    pathOK (dirs p q) (stair 12 p q) = true := by
  decide +kernel

theorem band_digitallyConvex : DigitallyConvex band := fun p hp q hq =>
  have h := stair_ok p q ((mem_band p).1 hp) ((mem_band q).1 hq)
  ⟨dirs p q, h.1, stair 12 p q, h.2.1, h.2.2.1, isPath_of_pathOK _ _ h.2.2.2⟩

theorem band_meetsAllLines : MeetsAllLines band := by
  refine ⟨fun x => ⟨x, ?_⟩, fun y => ⟨y, ?_⟩⟩ <;> simp [band]

end OpenProblemsLab.Sportiello
