import Mathlib

/-!
# OT-1: the Erveš–Tepeh conjecture on `(1,2)`-domination in cubic graphs is false

For a graph `G`, a set `S` of vertices is `(1,2)`-dominating if every vertex outside `S` has a
neighbour in `S` and every vertex of `S` has at least two neighbours in `S`; `γ₁,₂(G)` is the least
size of such a set. `c_ind(G)` is the largest size of a vertex set inducing a 2-regular subgraph.
Erveš and Tepeh conjectured: if a cubic graph `G` on `n` vertices has `c_ind(G) ≥ n/2 + 2`, then
`γ₁,₂(G) ≤ c_ind(G)`.

Knor, Sedlar and Škrekovski (arXiv:2608.17851) disproved this with a family `H(k)` on `16 + 4k`
vertices. We check the smallest member `H(1)` (20 vertices): it is cubic, `c_ind(H(1)) = 12 = n/2 + 2`
and `γ₁,₂(H(1)) = 13`.

Vertex numbering (paper's names, Definition 5 with `k = 1`): @ORDER@.

The bounds `γ₁,₂ ≥ 13` and `c_ind ≤ 12` are kernel searches over the 2^20 subsets, written as nested
statements so that the kernel prunes a partial choice as soon as some vertex and all its neighbours
are decided (about 18,000 and 3,000 search nodes).
-/

namespace OpenProblemsLab.OneTwoDomination

open SimpleGraph Finset

/-! ## Definitions -/

/-- `S` is `(1,2)`-dominating: every vertex outside `S` has a neighbour in `S`, and every vertex
of `S` has at least two neighbours in `S`. -/
def IsOneTwoDominating {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Prop :=
  (∀ v ∉ S, ∃ u ∈ S, G.Adj v u) ∧ ∀ v ∈ S, 2 ≤ (G.neighborFinset v ∩ S).card

/-- The `(1,2)`-domination number `γ₁,₂(G)`. -/
noncomputable def gammaOneTwo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  sInf {k | ∃ S, IsOneTwoDominating G S ∧ S.card = k}

/-- `R` induces a 2-regular subgraph. -/
def IsInducedTwoRegular {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Finset (Fin n)) : Prop :=
  ∀ v ∈ R, (G.neighborFinset v ∩ R).card = 2

instance {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    DecidablePred (IsInducedTwoRegular G) := fun R => by
  unfold IsInducedTwoRegular; infer_instance

/-- The induced cycles vertex number `c_ind(G)`: the largest size of a vertex set inducing a
2-regular subgraph. -/
def cInd {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((univ : Finset (Finset (Fin n))).filter (IsInducedTwoRegular G)).sup card

/-- Erveš–Tepeh: a cubic graph on `n` vertices with `c_ind(G) ≥ n/2 + 2` has
`γ₁,₂(G) ≤ c_ind(G)` (stated as `n + 4 ≤ 2 c_ind(G)`). -/
def ErvesTepehConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → n + 4 ≤ 2 * cInd G → gammaOneTwo G ≤ cInd G

/-! ## Bridging lemmas -/

/-- Local condition of a `(1,2)`-dominating set at a vertex with neighbours `x, y, z`. -/
def DomCond (bv bx by_ bz : Bool) : Prop :=
  (bv = true ∧ 2 ≤ bx.toNat + by_.toNat + bz.toNat) ∨ (bv = false ∧ (bx = true ∨ by_ = true ∨ bz = true))

instance (bv bx by_ bz : Bool) : Decidable (DomCond bv bx by_ bz) := by
  unfold DomCond; infer_instance

/-- Local condition of an induced 2-regular set at a vertex with neighbours `x, y, z`. -/
def IndCond (bv bx by_ bz : Bool) : Prop :=
  bv = true → bx.toNat + by_.toNat + bz.toNat = 2

instance (bv bx by_ bz : Bool) : Decidable (IndCond bv bx by_ bz) := by
  unfold IndCond; infer_instance

theorem card_inter3 {n : ℕ} (S : Finset (Fin n)) (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    (({x, y, z} : Finset (Fin n)) ∩ S).card =
      (decide (x ∈ S)).toNat + (decide (y ∈ S)).toNat + (decide (z ∈ S)).toNat := by
  rw [← Finset.filter_mem_eq_inter, Finset.card_filter,
    Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S <;> simp [hx, hy, hz]

theorem domCond_of {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {S : Finset (Fin n)}
    (h : IsOneTwoDominating G S) (v x y z : Fin n) (hN : G.neighborFinset v = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    DomCond (decide (v ∈ S)) (decide (x ∈ S)) (decide (y ∈ S)) (decide (z ∈ S)) := by
  by_cases hv : v ∈ S
  · left
    refine ⟨by simp [hv], ?_⟩
    have := h.2 v hv
    rwa [hN, card_inter3 S x y z hxy hxz hyz] at this
  · right
    refine ⟨by simp [hv], ?_⟩
    obtain ⟨u, huS, hu⟩ := h.1 v hv
    have : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hu
    rw [hN] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl <;> simp [huS]

theorem indCond_of {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R : Finset (Fin n)}
    (h : IsInducedTwoRegular G R) (v x y z : Fin n) (hN : G.neighborFinset v = {x, y, z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IndCond (decide (v ∈ R)) (decide (x ∈ R)) (decide (y ∈ R)) (decide (z ∈ R)) := by
  intro hv
  have := h v (by simpa using hv)
  rwa [hN, card_inter3 R x y z hxy hxz hyz] at this

theorem sum_card {n : ℕ} (S : Finset (Fin n)) : ∑ i, (decide (i ∈ S)).toNat = S.card := by
  have : ∀ i : Fin n, (decide (i ∈ S)).toNat = if i ∈ S then 1 else 0 := by
    intro i; by_cases h : i ∈ S <;> simp [h]
  simp only [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

theorem vec_eq (f : Fin 20 → Bool) :
    ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15, f 16,
      f 17, f 18, f 19] = f := by
  funext i; fin_cases i <;> rfl

/-! ## The graph `H(1)` -/

/-- The 30 edges of `H(1)`. -/
def edges : List (ℕ × ℕ) := [@EDGES@]

/-- Adjacency as a Boolean function. -/
def adjB (u v : Fin 20) : Bool :=
  edges.any fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

theorem adjB_symm : ∀ u v, adjB u v = adjB v u := by decide +kernel
theorem adjB_irrefl : ∀ u, adjB u u = false := by decide +kernel

/-- The graph `H(1)` of Knor–Sedlar–Škrekovski. -/
def H : SimpleGraph (Fin 20) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel H.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

@NBR@

theorem H_cubic : H.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide +kernel

/-! ## Kernel searches -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- No `(1,2)`-dominating set of `H(1)` has at most 12 vertices (nested search). -/
theorem search12 :
@SEARCH12@ := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- No induced 2-regular set of `H(1)` has at least 13 vertices (nested search). -/
theorem searchInd :
@SEARCHIND@ := by
  decide +kernel

/-! ## The values -/

theorem card_ge_of_oneTwo (S : Finset (Fin 20)) (h : IsOneTwoDominating H S) : 13 ≤ S.card := by
  by_contra hc
  have hv := vec_eq (fun i => decide (i ∈ S))
  exact search12
      @ARGS12@
      (by rw [hv, sum_card]; omega)

theorem card_le_of_ind (R : Finset (Fin 20)) (h : IsInducedTwoRegular H R) : R.card ≤ 12 := by
  by_contra hc
  have hv := vec_eq (fun i => decide (i ∈ R))
  exact searchInd
      @ARGSIND@
      (by rw [hv, sum_card]; omega)

/-- A `(1,2)`-dominating set with 13 vertices. -/
theorem S0_oneTwo : IsOneTwoDominating H @S0@ := by
  unfold IsOneTwoDominating; decide +kernel

/-- An induced 2-regular set with 12 vertices. -/
theorem R0_ind : IsInducedTwoRegular H @R0@ := by
  unfold IsInducedTwoRegular; decide +kernel

theorem gammaOneTwo_H : gammaOneTwo H = 13 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, S0_oneTwo, rfl⟩
  · exact le_csInf ⟨13, _, S0_oneTwo, rfl⟩ fun k ⟨S, hS, hk⟩ => hk ▸ card_ge_of_oneTwo S hS

theorem cInd_H : cInd H = 12 := by
  apply le_antisymm
  · exact Finset.sup_le fun R hR => card_le_of_ind R (Finset.mem_filter.mp hR).2
  · exact Finset.le_sup (f := card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R0_ind⟩)

/-- **OT-1.** The Erveš–Tepeh conjecture is false: `H(1)` is cubic on 20 vertices with
`c_ind = 12 = 20/2 + 2` but `γ₁,₂ = 13`. -/
theorem not_ervesTepehConjecture : ¬ ErvesTepehConjecture := by
  intro h
  have := h 20 H H_cubic (by rw [cInd_H])
  rw [gammaOneTwo_H, cInd_H] at this
  omega

end OpenProblemsLab.OneTwoDomination
