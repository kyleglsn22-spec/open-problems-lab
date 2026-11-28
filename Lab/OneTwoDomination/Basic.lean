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

Vertex numbering (paper's names, Definition 5 with `k = 1`): a1 = 0, a2 = 1, u01 = 2, u02 = 3, u03 = 4, u11 = 5, u12 = 6, u13 = 7, m1 = 8, u21 = 9, u22 = 10, u23 = 11, v1 = 12, v2 = 13, v3 = 14, z1 = 15, z2 = 16, z3 = 17, b1 = 18, b2 = 19.

The bounds `γ₁,₂ ≥ 13` and `c_ind ≤ 12` are kernel searches over the 2^20 subsets, written as nested
statements so that the kernel prunes a partial choice as soon as some vertex and all its neighbours
are decided (about 18,000 and 3,000 search nodes). To keep kernel memory under the CI limit the
`γ₁,₂` search is split by hand into cases on the first few vertices (`Search12*.lean`, one import
chain); `SearchInd.lean` holds the `c_ind` search and `Main.lean` the final theorem.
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
`γ₁,₂(G) ≤ c_ind(G)` (stated as `n + 4 ≤ 2 c_ind(G)`). The conjecture as quoted in 2608.17851
(Conjecture 2) does not ask for connectivity; we add it, which only makes the statement weaker
and its refutation stronger. -/
def ErvesTepehConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → G.IsRegularOfDegree 3 → n + 4 ≤ 2 * cInd G → gammaOneTwo G ≤ cInd G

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
def edges : List (ℕ × ℕ) := [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (8, 5), (5, 9), (3, 6), (8, 6), (6, 10), (4, 7), (8, 7), (7, 11), (9, 10), (9, 12), (10, 12), (11, 13), (11, 14), (13, 14), (18, 15), (18, 16), (18, 17), (19, 15), (19, 16), (19, 17), (12, 15), (13, 16), (14, 17)]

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

theorem nbr_0 : H.neighborFinset 0 = {2, 3, 4} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_1 : H.neighborFinset 1 = {2, 3, 4} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_2 : H.neighborFinset 2 = {0, 1, 5} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_3 : H.neighborFinset 3 = {0, 1, 6} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_4 : H.neighborFinset 4 = {0, 1, 7} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_5 : H.neighborFinset 5 = {2, 8, 9} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_6 : H.neighborFinset 6 = {3, 8, 10} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_7 : H.neighborFinset 7 = {4, 8, 11} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_8 : H.neighborFinset 8 = {5, 6, 7} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_9 : H.neighborFinset 9 = {5, 10, 12} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_10 : H.neighborFinset 10 = {6, 9, 12} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_11 : H.neighborFinset 11 = {7, 13, 14} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_12 : H.neighborFinset 12 = {9, 10, 15} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_13 : H.neighborFinset 13 = {11, 14, 16} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_14 : H.neighborFinset 14 = {11, 13, 17} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_15 : H.neighborFinset 15 = {12, 18, 19} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_16 : H.neighborFinset 16 = {13, 18, 19} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_17 : H.neighborFinset 17 = {14, 18, 19} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_18 : H.neighborFinset 18 = {15, 16, 17} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem nbr_19 : H.neighborFinset 19 = {15, 16, 17} := by
  ext u
  simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  revert u
  decide +kernel

theorem H_cubic : H.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide +kernel


/-- A BFS tree of `H(1)` rooted at vertex `0`: parent and depth. -/
def par : Fin 20 → Fin 20 := ![0, 2, 0, 0, 0, 2, 3, 4, 5, 5, 6, 7, 9, 11, 11, 12, 13, 14, 15, 15]
def rk : Fin 20 → ℕ := ![0, 2, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6]

theorem par_spec : ∀ v : Fin 20, v ≠ 0 → adjB v (par v) = true ∧ rk (par v) < rk v := by
  decide +kernel

theorem rk_zero : ∀ v : Fin 20, rk v = 0 → v = 0 := by decide +kernel

theorem reach0 : ∀ d : ℕ, ∀ v : Fin 20, rk v ≤ d → H.Reachable 0 v := by
  intro d
  induction d with
  | zero => intro v hv; rw [rk_zero v (Nat.le_zero.mp hv)]
  | succ d ih =>
    intro v hv
    by_cases h0 : v = 0
    · rw [h0]
    · obtain ⟨hadj, hlt⟩ := par_spec v h0
      exact (ih (par v) (by omega)).trans (show H.Adj v (par v) from hadj).symm.reachable

theorem H_connected : H.Connected :=
  (connected_iff_exists_forall_reachable H).mpr ⟨0, fun v => reach0 _ v le_rfl⟩

end OpenProblemsLab.OneTwoDomination
