import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases

/-!
# Burckel's exact-distance higher-neighbourhood conjecture: counterexamples

B. D. Sullivan, *A Summary of Problems and Results related to the Caccetta–Häggkvist Conjecture*
(AIM 2006-13, arXiv:math/0605646), Conjecture 6.13, attributed to an unpublished manuscript of
S. Burckel: if a finite digraph has no directed cycle of length at most `k`, then some vertex `v`
satisfies `|N⁺_k(v)| ≥ |N⁺_{k-1}(v)|`, where `N⁺_r(v)` is the set of vertices at shortest directed
distance exactly `r` from `v`. (For `k = 2` this is Seymour's second-neighbourhood conjecture, which
stays open.)

A. Ferudun (zenodo 10.5281/zenodo.23445795, eulersolve AIM-COMBINATORICS-0181, Theorem 1) shows
that for `k ≥ 3` and `n > k(k+1)` the Cayley digraph `Cay(ℤ/n, {1, k, k+1})` has no directed cycle
of length `≤ k`, while every vertex has `2k - 1` vertices at distance `k - 1` and only `k + 1` at
distance `k`. We check the cases `k = 3, n = 13` (shells `5` and `4`) and `k = 4, n = 21`
(shells `7` and `5`) by kernel computation.

Directed walks are counted by length: `walk D l v w` holds when there is a directed walk with exactly
`l` arcs from `v` to `w`. "No directed cycle of length at most `k`" is the same as "no closed walk of
length between `1` and `k`" (a closed walk contains a directed cycle no longer than itself, and a
cycle is a closed walk).
-/

namespace OpenProblemsLab.Burckel

open Finset

variable {n : ℕ}

/-- `walk D l v w`: some directed walk with exactly `l` arcs goes from `v` to `w`. -/
def walk (D : Fin n → Fin n → Prop) [DecidableRel D] : ℕ → Fin n → Fin n → Bool
  | 0, v, w => decide (v = w)
  | l + 1, v, w => decide (∃ u, walk D l v u = true ∧ D u w)

/-- `N⁺_r(v)`: the vertices at shortest directed distance exactly `r` from `v`. -/
def shell (D : Fin n → Fin n → Prop) [DecidableRel D] (r : ℕ) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun w => walk D r v w = true ∧ ∀ l < r, walk D l v w = false

/-- `D` has no directed cycle of length at most `k` (directed girth `> k`). -/
def GirthGT (D : Fin n → Fin n → Prop) [DecidableRel D] (k : ℕ) : Prop :=
  ∀ l, 1 ≤ l → l ≤ k → ∀ v, walk D l v v = false

/-- Burckel's conjecture (Sullivan, Conjecture 6.13) for a given `k`: every nonempty finite digraph
with no directed cycle of length at most `k` has a vertex `v` with `|N⁺_k(v)| ≥ |N⁺_{k-1}(v)|`. -/
def BurckelConjecture (k : ℕ) : Prop :=
  ∀ (n : ℕ) (D : Fin n → Fin n → Prop) [DecidableRel D], 0 < n → GirthGT D k →
    ∃ v, (shell D (k - 1) v).card ≤ (shell D k v).card

/-- Ferudun's digraph `D_{k,n} = Cay(ℤ/n, {1, k, k+1})` on `Fin n`: arcs `x → x+1, x+k, x+k+1`. -/
def cay (k n : ℕ) (x y : Fin n) : Prop :=
  y.val = (x.val + 1) % n ∨ y.val = (x.val + k) % n ∨ y.val = (x.val + k + 1) % n

instance (k n : ℕ) : DecidableRel (cay k n) := fun x y => by unfold cay; infer_instance

theorem girth_3_13 : GirthGT (cay 3 13) 3 := by
  intro l h1 h2 v
  interval_cases l <;> revert v <;> decide +kernel

theorem shells_3_13 : ∀ v : Fin 13,
    (shell (cay 3 13) 2 v).card = 5 ∧ (shell (cay 3 13) 3 v).card = 4 := by
  decide +kernel

theorem not_burckelConjecture_3 : ¬ BurckelConjecture 3 := by
  intro h
  obtain ⟨v, hv⟩ := h 13 (cay 3 13) (by decide) girth_3_13
  have := shells_3_13 v
  simp only [show 3 - 1 = 2 from rfl] at hv
  omega

theorem girth_4_21 : GirthGT (cay 4 21) 4 := by
  intro l h1 h2 v
  interval_cases l <;> revert v <;> decide +kernel

theorem shells_4_21 : ∀ v : Fin 21,
    (shell (cay 4 21) 3 v).card = 7 ∧ (shell (cay 4 21) 4 v).card = 5 := by
  decide +kernel

theorem not_burckelConjecture_4 : ¬ BurckelConjecture 4 := by
  intro h
  obtain ⟨v, hv⟩ := h 21 (cay 4 21) (by decide) girth_4_21
  have := shells_4_21 v
  simp only [show 4 - 1 = 3 from rfl] at hv
  omega

end OpenProblemsLab.Burckel
