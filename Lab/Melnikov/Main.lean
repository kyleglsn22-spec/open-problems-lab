import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor

/-!
# Melnikov's valency-variety problem: a counterexample

The *valency-variety* `w(G)` of a finite graph `G` is the number of distinct vertex degrees.
Melnikov (problem recorded by Vizing, 1968; listed by Jensen and Toft, *Graph Coloring Problems*)
conjectured that every graph `G` on `n ≥ 2` vertices satisfies
`χ(G) > ⌈⌊w(G)/2⌋ / (n - w(G))⌉`.

A. Ferudun (zenodo 10.5281/zenodo.23261539, eulersolve OPG-46575, Remark 3.3) gives a
counterexample on `37` vertices: a complete tripartite core `K_{6,7,3}` on `A ∪ B ∪ C` with
pendant-type vertices attached so that the degrees are `0, 1, …, 29`, with `13` repeated eight
times. So `w = 30`, `n - w = 7`, and the bound is `⌈15/7⌉ = 3`, while `χ = 3`.

Vertex labels on `Fin 37`:
* `0–5`: `A = {x₁,…,x₆}`; `6–12`: `B = {x'₁,…,x'₇}`; `13–15`: `C = {γ₁,γ₂,γ₃}`;
* `16`: `y₀ ~ C`; `17`: `y₁ ~ x₁`; `18`: `y₂ ~ x₁,x₂`; `19`: `y₃ ~ x₁,x₂,x₃,γ₁,γ₂`;
  `20`: `y₄ ~ x₁,…,x₄`; `21`: `y₅ ~ x₁,…,x₅,γ₁`;
* `22–27`: `z_t ~ A ∪ {x'₁,…,x'_t}` for `t = 1,…,6`;
* `28–35`: `p₁,…,p₈ ~ A ∪ B`;
* `36`: an isolated vertex.
-/

namespace OpenProblemsLab.Melnikov

open Finset

/-- The valency-variety: the number of distinct vertex degrees. -/
def valencyVariety {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (univ.image fun v => G.degree v).card

/-- Melnikov's conjecture: `χ(G) > ⌈⌊w/2⌋/(n - w)⌉` for every graph on `n ≥ 2` vertices.
(Every graph on `n ≥ 2` vertices has two vertices of equal degree, so `n - w > 0`.) -/
def MelnikovConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    ((⌈((valencyVariety G / 2 : ℕ) : ℚ) / ((n : ℚ) - valencyVariety G)⌉).toNat : ℕ∞) <
      G.chromaticNumber

/-- Neighbours of vertex `i` with a smaller label. -/
def lower (i : ℕ) : List ℕ :=
  if 6 ≤ i ∧ i ≤ 12 then List.range 6
  else if 13 ≤ i ∧ i ≤ 15 then List.range 13
  else if i = 16 then [13, 14, 15]
  else if i = 17 then [0]
  else if i = 18 then [0, 1]
  else if i = 19 then [0, 1, 2, 13, 14]
  else if i = 20 then [0, 1, 2, 3]
  else if i = 21 then [0, 1, 2, 3, 4, 13]
  else if 22 ≤ i ∧ i ≤ 27 then List.range (6 + (i - 21))
  else if 28 ≤ i ∧ i ≤ 35 then List.range 13
  else []

/-- Boolean adjacency of Ferudun's graph. -/
def adjB (u v : Fin 37) : Bool := (lower u.val).contains v.val || (lower v.val).contains u.val

/-- Ferudun's 37-vertex graph `F₃^(3) + K₁`. -/
def G37 : SimpleGraph (Fin 37) := SimpleGraph.fromRel fun u v => adjB u v = true

instance : DecidableRel G37.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (adjB u v = true ∨ adjB v u = true)))

/-- The degree multiset: `0, …, 29`, with `13` taken eight times, so thirty distinct degrees. -/
theorem valencyVariety_G37 : valencyVariety G37 = 30 := by decide +kernel

/-- An explicit proper 3-colouring: `A ↦ 0`, `B ∪ {y₀,…,y₅} ↦ 1`, `C ∪ Z ∪ P ↦ 2`, isolated `↦ 0`. -/
def col (v : Fin 37) : Fin 3 :=
  if v.val < 6 then 0
  else if v.val < 13 then 1
  else if v.val < 16 then 2
  else if v.val < 22 then 1
  else if v.val < 36 then 2
  else 0

theorem col_valid : ∀ u v : Fin 37, adjB u v = true → col u ≠ col v := by decide +kernel

theorem G37_colorable : G37.Colorable 3 :=
  ⟨SimpleGraph.Coloring.mk col fun {u v} h => by
    rcases h.2 with h' | h'
    · exact col_valid u v h'
    · exact (col_valid v u h').symm⟩

theorem bound_G37 :
    (⌈((valencyVariety G37 / 2 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - valencyVariety G37)⌉).toNat = 3 := by
  rw [valencyVariety_G37]
  have : ⌈((30 / 2 : ℕ) : ℚ) / (((37 : ℕ) : ℚ) - ((30 : ℕ) : ℚ))⌉ = 3 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [this]; rfl

/-- **Melnikov's valency-variety conjecture is false.** -/
theorem not_melnikovConjecture : ¬ MelnikovConjecture := by
  intro h
  have h1 := h 37 (by norm_num) G37
  rw [bound_G37] at h1
  exact absurd G37_colorable.chromaticNumber_le (not_le.mpr h1)

end OpenProblemsLab.Melnikov
