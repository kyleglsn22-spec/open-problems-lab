import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Sportiello's conjecture on coloured permutations in convex shapes

Definitions follow Ferudun, "A Counterexample to a Conjecture of Sportiello on Coloured Permutations
in Convex Shapes" (eulersolve OWR-16164-019, zenodo 10.5281/zenodo.23006715, Sept 2026), §1, which writes
Sportiello's Oberwolfach 2018 problem (Oberwolfach Reports 15 (2018), pp. 1455–1457) in coordinates.

A cell is `(x, y)` with `x` the column (from the left) and `y` the row (from the top); indices are
0-based here (`Fin n`) instead of `1..n`, which changes nothing since all conditions are comparisons.
A shape is a set `λ` of cells of `[n]^2`. A permutation `σ` is identified with its cells `(i, σ i)`.
-/

namespace OpenProblemsLab.Sportiello

open Finset

variable {n : ℕ}

/-- The four unit-step directions. Rows are counted from the top, so `S` increases `y`. -/
inductive Dir | N | S | E | W
  deriving DecidableEq

instance : Fintype Dir := ⟨{.N, .S, .E, .W}, fun d => by cases d <;> decide⟩

/-- `Dir.Step d a b`: `b` is the cell one unit step from `a` in direction `d`. -/
def Dir.Step : Dir → Fin n × Fin n → Fin n × Fin n → Prop
  | .E, a, b => b.1.val = a.1.val + 1 ∧ b.2 = a.2
  | .W, a, b => a.1.val = b.1.val + 1 ∧ b.2 = a.2
  | .S, a, b => b.2.val = a.2.val + 1 ∧ b.1 = a.1
  | .N, a, b => a.2.val = b.2.val + 1 ∧ b.1 = a.1

/-- `IsPath lam D l`: the list of cells `l` stays inside `lam` and each consecutive pair is a unit
step in one of the directions in `D`. -/
def IsPath (lam : Finset (Fin n × Fin n)) (D : Finset Dir) : List (Fin n × Fin n) → Prop
  | [] => True
  | [a] => a ∈ lam
  | a :: b :: l => a ∈ lam ∧ (∃ d ∈ D, d.Step a b) ∧ IsPath lam D (b :: l)

/-- Digital convexity: any two cells of `lam` are joined, inside `lam`, by a path of unit steps that
uses at most two of the four directions. -/
def DigitallyConvex (lam : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ lam, ∀ q ∈ lam, ∃ D : Finset Dir, D.card ≤ 2 ∧
    ∃ l : List (Fin n × Fin n), l.head? = some p ∧ l.getLast? = some q ∧ IsPath lam D l

/-- `lam` meets every column and every row of `[n]^2` (so it has side exactly `n`). -/
def MeetsAllLines (lam : Finset (Fin n × Fin n)) : Prop :=
  (∀ x, ∃ y, (x, y) ∈ lam) ∧ (∀ y, ∃ x, (x, y) ∈ lam)

/-- `σ ∈ S_λ`: every cell `(i, σ i)` lies in `lam`. -/
def InShape (lam : Finset (Fin n × Fin n)) (σ : Fin n → Fin n) : Prop :=
  ∀ i, (i, σ i) ∈ lam

/-- `σ` has an occurrence of the 123-pattern whose two corner crosses lie in `lam`. -/
def Has123 (lam : Finset (Fin n × Fin n)) (σ : Fin n → Fin n) : Prop :=
  ∃ i₁ i₂ i₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ σ i₁ < σ i₂ ∧ σ i₂ < σ i₃ ∧
    (i₃, σ i₁) ∈ lam ∧ (i₁, σ i₃) ∈ lam

/-- `A_λ`: permutations in `lam` with no 123-pattern whose crosses lie in `lam`. -/
noncomputable def countA (lam : Finset (Fin n × Fin n)) : ℕ := by
  classical exact
    (univ.filter fun σ : Equiv.Perm (Fin n) => InShape lam σ ∧ ¬ Has123 lam σ).card

/-- A red pair (colour `true` = red): `i₁ < i₂`, `σ i₁ < σ i₂`, both red, cross `(i₁, σ i₂) ∈ lam`. -/
def HasRedPair (lam : Finset (Fin n × Fin n)) (σ : Fin n → Fin n) (c : Fin n → Bool) : Prop :=
  ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ σ i₁ < σ i₂ ∧ c i₁ = true ∧ c i₂ = true ∧ (i₁, σ i₂) ∈ lam

/-- A blue pair (colour `false` = blue): `i₁ < i₂`, `σ i₁ < σ i₂`, both blue, cross `(i₂, σ i₁) ∈ lam`. -/
def HasBluePair (lam : Finset (Fin n × Fin n)) (σ : Fin n → Fin n) (c : Fin n → Bool) : Prop :=
  ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ σ i₁ < σ i₂ ∧ c i₁ = false ∧ c i₂ = false ∧ (i₂, σ i₁) ∈ lam

/-- `B_λ`: pairs `(σ, c)` with `σ` in `lam` and `c` a red/blue colouring with no red pair and no
blue pair. -/
noncomputable def countB (lam : Finset (Fin n × Fin n)) : ℕ := by
  classical exact
    (univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Bool) =>
      InShape lam p.1 ∧ ¬ HasRedPair lam p.1 p.2 ∧ ¬ HasBluePair lam p.1 p.2).card

/-- Sportiello's conjecture (Oberwolfach Reports 2018, p. 1456): `B_λ ≥ A_λ` for every digitally
convex shape. (We also assume `lam` meets every row and column, which only weakens the conjecture.) -/
def SportielloConjecture : Prop :=
  ∀ (n : ℕ) (lam : Finset (Fin n × Fin n)), DigitallyConvex lam → MeetsAllLines lam →
    countA lam ≤ countB lam

/-- Ferudun's band `{(x, y) ∈ [7]^2 : -3 ≤ y - x ≤ 4}`. -/
def band : Finset (Fin 7 × Fin 7) :=
  univ.filter fun c => c.1.val ≤ c.2.val + 3 ∧ c.2.val ≤ c.1.val + 4

end OpenProblemsLab.Sportiello
