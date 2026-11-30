import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Graffiti.pc Conjecture 256 is false (claim G256-1)

E. DeLaViña, *Written on the Wall II* (conjectures of Graffiti.pc), Conjecture 256 (23 February
2007, listed as open): if `G` is a simple connected graph, then
`γₜ(G) ≥ 2 |N(A)| / max {|N(e)| : e an edge of G}`,
where `γₜ` is the total domination number, `A` is the set of vertices of minimum degree, `N(S)` is
the open neighbourhood of a vertex set and `N(e) = N(x) ∪ N(y)` for an edge `e = xy`.

T. Newton (zenodo 10.5281/zenodo.24427698, November 2026, Theorem 1) gives a 14-vertex
counterexample `G*`: the 11-cycle `x₀ … x₁₀` and a path `u – w – v`, with `w ~ x₀`,
`u ~ x₁, …, x₅` and `v ~ x₆, …, x₁₀`. Here `γₜ = 3` (`{u, w, v}`), the minimum degree is `3`,
`N(A)` is the whole vertex set and every edge neighbourhood has at most `9` vertices, so
`3 < 28 / 9`. We check this from the definitions.

Readings. For an edge `xy` the open union `N(x) ∪ N(y)` already contains `x` and `y`, so it equals
the closed union `N[x] ∪ N[y]`. We also refute the reading that removes the endpoints (a smaller
maximum, hence a stronger violation): `not_graffiti256_noEndpoints`. Since only `γₜ ≤ 3` is
needed, the convention for graphs without a total dominating set plays no role.

Labels: `xᵢ = i` for `i ≤ 10`, `u = 11`, `w = 12`, `v = 13`.
-/

namespace OpenProblemsLab.Graffiti256

open SimpleGraph Finset

variable {n : ℕ}

/-- `D` is a total dominating set: every vertex has a neighbour in `D`. -/
def IsTotalDominating (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, ∃ u ∈ D, G.Adj v u

/-- The total domination number (`sInf` of the sizes of total dominating sets). -/
noncomputable def totalDomNum (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ D : Finset (Fin n), D.card = k ∧ IsTotalDominating G D}

/-- `A`: the vertices of minimum degree. -/
def minDegSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  univ.filter fun v => G.degree v = G.minDegree

/-- `N(A)`: the open neighbourhood of the minimum-degree vertices. -/
def nbhdMinDeg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  univ.filter fun v => ∃ a ∈ minDegSet G, G.Adj v a

/-- `N(e) = N(x) ∪ N(y)` for `e = xy`. -/
def edgeNbhd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) : Finset (Fin n) :=
  univ.filter fun z => G.Adj x z ∨ G.Adj y z

/-- `max {|N(e)| : e ∈ E(G)}`. -/
def maxEdgeNbhd (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).sup fun p => (edgeNbhd G p.1 p.2).card

/-- The same maximum with the endpoints removed from each edge neighbourhood. -/
def maxEdgeNbhd' (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).sup
    fun p => ((edgeNbhd G p.1 p.2).erase p.1 |>.erase p.2).card

/-- **Graffiti.pc Conjecture 256** (Written on the Wall II, 2007). -/
def Conjecture256 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    (2 * (nbhdMinDeg G).card : ℚ) / maxEdgeNbhd G ≤ totalDomNum G

/-- Conjecture 256 with the endpoints removed from each edge neighbourhood. -/
def Conjecture256NoEndpoints : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    (2 * (nbhdMinDeg G).card : ℚ) / maxEdgeNbhd' G ≤ totalDomNum G

/-! ## Newton's graph `G*` -/

/-- The adjacency of `G*` in one direction. -/
def rel (a b : Fin 14) : Prop :=
  (a.val ≤ 10 ∧ b.val ≤ 10 ∧ (b.val = (a.val + 1) % 11)) ∨
  (a = 11 ∧ b = 12) ∨ (a = 12 ∧ b = 13) ∨ (a = 12 ∧ b = 0) ∨
  (a = 11 ∧ 1 ≤ b.val ∧ b.val ≤ 5) ∨ (a = 13 ∧ 6 ≤ b.val ∧ b.val ≤ 10)

instance : DecidableRel rel := fun a b => by unfold rel; infer_instance

/-- Newton's 14-vertex graph `G*`. -/
def Gs : SimpleGraph (Fin 14) := SimpleGraph.fromRel rel

instance : DecidableRel Gs.Adj := fun a b => by unfold Gs; infer_instance

theorem Gs_card_edges : Gs.edgeFinset.card = 24 := by decide +kernel

theorem Gs_connected : Gs.Connected := by
  have h : ∀ v : Fin 14, v = 0 ∨ ∃ p : Fin 14, p < v ∧ Gs.Adj p v := by decide +kernel
  have : Nonempty (Fin 14) := ⟨0⟩
  have r : ∀ k (w : Fin 14), w.val = k → Gs.Reachable 0 w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw
      rcases h w with rfl | ⟨p, hp, hpw⟩
      · exact SimpleGraph.Reachable.refl _
      · exact (ih p.val (hw ▸ hp) p rfl).trans hpw.reachable
  exact ⟨fun u v => (r _ u rfl).symm.trans (r _ v rfl)⟩

theorem Gs_degree : ∀ v : Fin 14, Gs.degree v = if v = 11 ∨ v = 13 then 6 else 3 := by
  decide +kernel

theorem Gs_minDegree : Gs.minDegree = 3 := by
  apply le_antisymm
  · have := Gs.minDegree_le_degree 0
    rw [Gs_degree] at this
    simpa using this
  · apply Gs.le_minDegree_of_forall_le_degree
    intro v
    rw [Gs_degree]
    split <;> omega

theorem Gs_nbhdMinDeg : (nbhdMinDeg Gs).card = 14 := by
  have hA : minDegSet Gs = univ.filter fun v => Gs.degree v = 3 := by
    unfold minDegSet; rw [Gs_minDegree]
  have hA' : minDegSet Gs = univ.filter fun v : Fin 14 => ¬ (v = 11 ∨ v = 13) := by
    rw [hA]; ext v; simp only [mem_filter, mem_univ, true_and, Gs_degree]; split <;> simp_all
  unfold nbhdMinDeg; rw [hA']; decide +kernel

theorem Gs_maxEdgeNbhd_le : maxEdgeNbhd Gs ≤ 9 := by
  unfold maxEdgeNbhd; apply Finset.sup_le; decide +kernel

theorem Gs_maxEdgeNbhd_pos : 0 < maxEdgeNbhd Gs := by
  have hm : ((11 : Fin 14), (12 : Fin 14)) ∈ univ.filter fun p : Fin 14 × Fin 14 => Gs.Adj p.1 p.2 :=
    by decide +kernel
  have := Finset.le_sup (f := fun p : Fin 14 × Fin 14 => (edgeNbhd Gs p.1 p.2).card) hm
  have h9 : (edgeNbhd Gs 11 12).card = 9 := by decide +kernel
  unfold maxEdgeNbhd; simp only at this; omega

theorem Gs_maxEdgeNbhd'_le : maxEdgeNbhd' Gs ≤ 9 := by
  unfold maxEdgeNbhd'; apply Finset.sup_le; decide +kernel

theorem Gs_maxEdgeNbhd'_pos : 0 < maxEdgeNbhd' Gs := by
  have hm : ((11 : Fin 14), (12 : Fin 14)) ∈ univ.filter fun p : Fin 14 × Fin 14 => Gs.Adj p.1 p.2 :=
    by decide +kernel
  have := Finset.le_sup
    (f := fun p : Fin 14 × Fin 14 => ((edgeNbhd Gs p.1 p.2).erase p.1 |>.erase p.2).card) hm
  have h7 : (((edgeNbhd Gs 11 12).erase 11).erase 12).card = 7 := by decide +kernel
  unfold maxEdgeNbhd'; simp only at this; omega

/-- `{u, w, v}` is a total dominating set, so `γₜ(G*) ≤ 3`. -/
theorem Gs_totalDomNum_le : totalDomNum Gs ≤ 3 := by
  apply Nat.sInf_le
  exact ⟨{11, 12, 13}, by decide +kernel, by unfold IsTotalDominating; decide +kernel⟩

/-- No two vertices totally dominate `G*`, so `γₜ(G*) = 3` (not needed for the refutation). -/
theorem Gs_no_two : ∀ a b : Fin 14, ¬ IsTotalDominating Gs {a, b} := by
  unfold IsTotalDominating; decide +kernel

theorem refute (M : ℕ) (hM : 0 < M) (hM9 : M ≤ 9) :
    ¬ ((2 * (nbhdMinDeg Gs).card : ℚ) / M ≤ totalDomNum Gs) := by
  rw [Gs_nbhdMinDeg]
  have ht : (totalDomNum Gs : ℚ) ≤ 3 := by exact_mod_cast Gs_totalDomNum_le
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have hM9' : (M : ℚ) ≤ 9 := by exact_mod_cast hM9
  intro h
  rw [div_le_iff₀ hM'] at h
  push_cast at h
  nlinarith

/-- **Graffiti.pc Conjecture 256 is false**: `γₜ(G*) = 3 < 28/9`. -/
theorem not_graffiti256 : ¬ Conjecture256 := fun h =>
  refute _ Gs_maxEdgeNbhd_pos Gs_maxEdgeNbhd_le (h 14 Gs Gs_connected)

/-- The reading without endpoints fails too: `3 < 28/7`. -/
theorem not_graffiti256_noEndpoints : ¬ Conjecture256NoEndpoints := fun h =>
  refute _ Gs_maxEdgeNbhd'_pos Gs_maxEdgeNbhd'_le (h 14 Gs Gs_connected)

end OpenProblemsLab.Graffiti256
