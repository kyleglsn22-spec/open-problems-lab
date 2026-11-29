import Mathlib

/-!
# GMM-1: the Gravier–Maffray–Mohar clique-partition conjecture is false

For a graph `G` on `n` vertices and `m ≥ n` (we only use `m = n`), a list assignment `L` is *admissible* if every list
has exactly `m` colours and the lists of distinct non-adjacent vertices are disjoint. `N_L` is the
number of distinct colour sets `φ(V)` over proper `L`-colourings `φ`, and
`f'(G, m) = min_L N_L`. A clique partition `Q` of `G` gives the value `∏_{Q} C(m, |Q|)`;
`w(G, m)` is the least such value. Gravier, Maffray and Mohar (Discrete Math. 2003, Conj. 1)
conjectured `f(G) = w(G)`, where `f(G) = f'(G, n)` by their Lemma 1; Wu and Zhang (Appl. Math.
Lett. 2006, Conj. 2.5) extended this to `f'(G, m) = w(G, m)` for all `m ≥ n`.

arXiv:2611.07924 (Theorem 1.3) disproves both with the clique blow-up `G₅,₄ = C₅[K₄]` on 20
vertices: `f'(G₅,₄, 20) ≤ C(50, 20) < C(20, 8)² C(20, 4) = w(G₅,₄, 20)`. This file checks in Lean
that `f'(G₅,₄, 20) ≤ C(50, 20) < C(20, 8)² C(20, 4) ≤ w(G₅,₄, 20)` (the equality for `w` is the
paper's, and `audit/clique_partition_check.py` confirms it). We state the conjecture in the `f'(G, n) = w(G, n)` form (the case `m = n` of Wu–Zhang);
by GMM's Lemma 1 this is exactly their Conjecture 1.

* Upper bound: lists `L(v) = B_i ∪ B_{i+1}` for `v ∈ V_i`, with `B_0, …, B_4` disjoint blocks of
  10 colours, are admissible; every proper colouring is injective, so each colour set is a
  20-subset of the 50 colours.
* Lower bound: a clique of `C₅[K₄]` meets at most two classes (as `C₅` has no triangle), so it
  has at most 8 vertices; a table `minProd` of the least product for each total size, checked
  by the kernel, bounds every clique partition below by `C(20, 8)² C(20, 4)`.
-/

namespace OpenProblemsLab.CliquePartition

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Admissible list assignments: lists of exactly `m` colours, disjoint at distinct
non-adjacent vertices. -/
def Admissible (G : SimpleGraph V) (m : ℕ) (L : V → Finset ℕ) : Prop :=
  (∀ v, (L v).card = m) ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → Disjoint (L u) (L v)

/-- The colour sets `φ(V)` of the proper `L`-colourings `φ`. -/
def colourSets (G : SimpleGraph V) (L : V → Finset ℕ) : Set (Finset ℕ) :=
  {S | ∃ φ : V → ℕ, (∀ v, φ v ∈ L v) ∧ (∀ u v, G.Adj u v → φ u ≠ φ v) ∧ S = univ.image φ}

/-- `f'(G, m)`: the least number of colour sets over admissible assignments. -/
noncomputable def fPrime (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {k | ∃ L, Admissible G m L ∧ k = (colourSets G L).ncard}

/-- `w(G, m)`: the least value of `∏_{Q} C(m, |Q|)` over partitions of `V` into cliques. -/
noncomputable def w (G : SimpleGraph V) (m : ℕ) : ℕ :=
  sInf {k | ∃ P : Finpartition (univ : Finset V), (∀ Q ∈ P.parts, G.IsClique (Q : Set V)) ∧
    k = ∏ Q ∈ P.parts, m.choose Q.card}

/-- **The clique-partition conjecture** (Gravier–Maffray–Mohar 2003, Conj. 1, in the form
`f'(G, n) = w(G, n)`; the `m = n` case of Wu–Zhang 2006, Conj. 2.5). -/
def CliquePartitionConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), fPrime G n = w G n

/-! ### The graph `G₅,₄ = C₅[K₄]` -/

/-- The class `V_i` (`i = v / 4`) of a vertex. -/
def cls (v : Fin 20) : Fin 5 := ⟨v.val / 4, by omega⟩

/-- Adjacency in `C₅`. -/
def c5Adj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel c5Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `C₅[K₄]`: distinct vertices are adjacent iff they are in the same class or in classes
adjacent in `C₅`. -/
def G54 : SimpleGraph (Fin 20) where
  Adj u v := u ≠ v ∧ (cls u = cls v ∨ c5Adj (cls u) (cls v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm)
    (fun e => Or.inr (e.elim Or.inr Or.inl))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G54.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-! ### Upper bound -/

/-- The block `B_i = {10 i, …, 10 i + 9}`. -/
def blk (i : Fin 5) : Finset ℕ := Ico (10 * i.val) (10 * i.val + 10)

/-- The lists `L(v) = B_i ∪ B_{i+1}` for `v ∈ V_i`. -/
def L54 (v : Fin 20) : Finset ℕ := blk (cls v) ∪ blk (cls v + 1)

theorem L54_card : ∀ v, (L54 v).card = 20 := by decide

theorem L54_disj : ∀ u v, u ≠ v → ¬ G54.Adj u v → Disjoint (L54 u) (L54 v) := by decide

theorem L54_sub : ∀ v, L54 v ⊆ range 50 := by decide

theorem admissible_L54 : Admissible G54 20 L54 := ⟨L54_card, L54_disj⟩

theorem colourSets_sub : colourSets G54 L54 ⊆ ↑(powersetCard 20 (range 50)) := by
  rintro S ⟨φ, hL, hP, rfl⟩
  have inj : Function.Injective φ := by
    intro u v h
    by_contra hne
    by_cases ha : G54.Adj u v
    · exact hP u v ha h
    · exact Finset.disjoint_left.mp (L54_disj u v hne ha) (hL u) (h ▸ hL v)
  rw [Finset.mem_coe, mem_powersetCard]
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨v, -, rfl⟩ := mem_image.mp hc
    exact L54_sub v (hL v)
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]

theorem fPrime_le : fPrime G54 20 ≤ Nat.choose 50 20 := by
  have h1 : (colourSets G54 L54).ncard ≤ Nat.choose 50 20 := by
    calc (colourSets G54 L54).ncard ≤ (↑(powersetCard 20 (range 50)) : Set (Finset ℕ)).ncard :=
          Set.ncard_le_ncard colourSets_sub (Finset.finite_toSet _)
      _ = Nat.choose 50 20 := by rw [Set.ncard_coe_finset, card_powersetCard, card_range]
  exact (Nat.sInf_le (s := {k | ∃ L, Admissible G54 20 L ∧ k = (colourSets G54 L).ncard})
    ⟨L54, admissible_L54, rfl⟩).trans h1

/-! ### Lower bound -/

/-- `C₅` has no triangle, so a set of classes that is a clique in `C₅` has at most 2 elements. -/
theorem c5_clique_card : ∀ T : Finset (Fin 5),
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → c5Adj i j) → T.card ≤ 2 := by decide

theorem fiber_card (i : Fin 5) : (univ.filter fun v : Fin 20 => cls v = i).card ≤ 4 := by
  revert i; decide

theorem clique_card_le (Q : Finset (Fin 20)) (hQ : G54.IsClique (Q : Set (Fin 20))) :
    Q.card ≤ 8 := by
  have hT : (Q.image cls).card ≤ 2 := by
    apply c5_clique_card
    intro i hi j hj hij
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    have hne : u ≠ v := fun h => hij (h ▸ rfl)
    exact (hQ hu hv hne).2.resolve_left hij
  have hfib : ∀ i ∈ Q.image cls, (Q.filter fun v => cls v = i).card ≤ 4 := fun i _ =>
    (card_le_card (filter_subset_filter _ (subset_univ Q))).trans (fiber_card i)
  calc Q.card ≤ 4 * (Q.image cls).card := card_le_mul_card_image Q 4 hfib
    _ ≤ 4 * 2 := Nat.mul_le_mul_left 4 hT
    _ = 8 := rfl

/-- `minProd r` is the least `∏ C(20, s)` over multisets of sizes `1 ≤ s ≤ 8` with sum `r`. -/
def minProd : List ℕ :=
  [1, 20, 190, 1140, 4845, 15504, 38760, 77520, 125970, 2519400, 23934300, 143605800,
    610324650, 1953038880, 4882597200, 9765194400, 15868440900, 317368818000, 3015003771000,
    18090022626000, 76882596160500]

/-- The table is sub-multiplicative in the sense needed: `minProd r ≤ C(20, s) · minProd (r - s)`. -/
theorem minProd_step : ∀ r < 21, ∀ s ∈ Icc 1 8, s ≤ r →
    minProd.getD r 0 ≤ Nat.choose 20 s * minProd.getD (r - s) 0 := by decide

theorem minProd_zero : minProd.getD 0 0 = 1 := rfl

theorem prod_ge (M : Multiset ℕ) (hM : ∀ s ∈ M, 1 ≤ s ∧ s ≤ 8) (h20 : M.sum ≤ 20) :
    minProd.getD M.sum 0 ≤ (M.map (Nat.choose 20)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp [minProd]
  | cons s M ih =>
    have hs := hM s (Multiset.mem_cons_self s M)
    have hM' : ∀ t ∈ M, 1 ≤ t ∧ t ≤ 8 := fun t ht => hM t (Multiset.mem_cons_of_mem ht)
    simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons] at h20 ⊢
    have step := minProd_step (s + M.sum) (by omega) s (mem_Icc.mpr hs) (by omega)
    rw [show s + M.sum - s = M.sum by omega] at step
    exact step.trans (Nat.mul_le_mul_left _ (ih hM' (by omega)))

theorem w_ge : Nat.choose 20 8 ^ 2 * Nat.choose 20 4 ≤ w G54 20 := by
  apply le_csInf
  · refine ⟨_, ⊥, ?_, rfl⟩
    intro Q hQ
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.mp hQ
    rw [coe_singleton]
    exact SimpleGraph.isClique_singleton v
  · rintro k ⟨P, hP, rfl⟩
    have hsum : (P.parts.val.map card).sum = 20 := by
      rw [← Finset.sum_eq_multiset_sum, P.sum_card_parts, card_univ, Fintype.card_fin]
    have key := prod_ge (P.parts.val.map card) (by
      intro s hs
      obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hs
      exact ⟨card_pos.mpr (P.nonempty_of_mem_parts hQ), clique_card_le Q (hP Q hQ)⟩)
      hsum.le
    rw [hsum, Multiset.map_map] at key
    calc Nat.choose 20 8 ^ 2 * Nat.choose 20 4 = minProd.getD 20 0 := by decide
      _ ≤ _ := key
      _ = ∏ Q ∈ P.parts, Nat.choose 20 Q.card := rfl

/-- **The clique-partition conjecture is false**: for `G₅,₄ = C₅[K₄]` on 20 vertices,
`f'(G, 20) ≤ C(50, 20) < C(20, 8)² C(20, 4) ≤ w(G, 20)`. -/
theorem not_cliquePartitionConjecture : ¬ CliquePartitionConjecture := by
  intro h
  have e := h 20 G54
  have h1 := fPrime_le
  have h2 := w_ge
  have : Nat.choose 50 20 < Nat.choose 20 8 ^ 2 * Nat.choose 20 4 := by decide
  omega

end OpenProblemsLab.CliquePartition
