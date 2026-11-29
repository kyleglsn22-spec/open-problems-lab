import Mathlib

/-!
# Koch–Narayan Conjecture 1 is false

G. Koch and D. Narayan (arXiv:2511.01719v1, Conjecture 1) conjecture: if `G` is a bipartite graph
without isolated vertices, of order `n` and domination number `γ`, with a unique minimum
dominating set, and `γ ≥ 2`, `n ≥ 3γ`, then `G` has at most `m(n, γ)` edges, where
`m(n,γ) = 2γ + 2⌈γ/2⌉⌊γ/2⌋ + min{n − 3γ, 2⌈γ/2⌉ − ⌊γ/2⌋ + 1}(2⌈γ/2⌉ + 1)
  + ∑_{i=1}^{Φ} ((2⌈γ/2⌉ + 1) + ⌈i/2⌉)` and `Φ(n,γ) = max(0, n − 3γ − 2⌈γ/2⌉ − ⌊γ/2⌋ + 1)`.

The 13-vertex bipartite graph `G13` below (found by Demonstrandum, artifacts repository, 2026)
has `γ = 4`, unique minimum dominating set `{0, 1, 8, 9}` and 22 edges, while `m(13, 4) = 21`.
The printed `Φ` is probably meant as `max(0, n − 3γ − (2⌈γ/2⌉ − ⌊γ/2⌋ + 1))`; both readings give
`Φ(13, 4) = 0`, and we refute both (`not_kochNarayan_literal`, `not_kochNarayan_corrected`).

Sides: `{0,…,5}` and `{6,…,12}`.
-/

namespace OpenProblemsLab.KochNarayan

open SimpleGraph Finset

/-! ## Definitions -/

/-- `S` dominates `G`: every vertex is in `S` or has a neighbour in `S`. -/
def IsDominatingSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ S ∨ ∃ u ∈ S, G.Adj v u

/-- The domination number `γ(G)`. -/
noncomputable def dominationNumber {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ S, IsDominatingSet G S ∧ S.card = k}

/-- The bound `m(n, γ)` with the number of tail terms `Φ` given explicitly. -/
def mCore (Φ n γ : ℕ) : ℤ :=
  let c : ℤ := ((γ + 1) / 2 : ℕ)  -- ⌈γ/2⌉
  let f : ℤ := (γ / 2 : ℕ)        -- ⌊γ/2⌋
  2 * γ + 2 * c * f + min ((n : ℤ) - 3 * γ) (2 * c - f + 1) * (2 * c + 1) +
    ∑ i ∈ Finset.Icc 1 Φ, ((2 * c + 1) + (((i + 1) / 2 : ℕ) : ℤ))

/-- `Φ` exactly as printed: `max(0, n − 3γ − 2⌈γ/2⌉ − ⌊γ/2⌋ + 1)`. -/
def phiLiteral (n γ : ℕ) : ℕ :=
  ((n : ℤ) - 3 * γ - 2 * ((γ + 1) / 2 : ℕ) - (γ / 2 : ℕ) + 1).toNat

/-- `Φ` with the parenthesised reading: `max(0, n − 3γ − (2⌈γ/2⌉ − ⌊γ/2⌋ + 1))`. -/
def phiCorrected (n γ : ℕ) : ℕ :=
  ((n : ℤ) - 3 * γ - (2 * ((γ + 1) / 2 : ℕ) - (γ / 2 : ℕ) + 1)).toNat

/-- Koch–Narayan Conjecture 1, for a given reading `Φ` of the tail length. Bipartite means
properly 2-colourable. -/
def KochNarayanConjecture (Φ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Colorable 2 → (∀ v, ∃ w, G.Adj v w) →
      (∃! D, IsDominatingSet G D ∧ D.card = dominationNumber G) →
      2 ≤ dominationNumber G → 3 * dominationNumber G ≤ n →
        (G.edgeFinset.card : ℤ) ≤ mCore (Φ n (dominationNumber G)) n (dominationNumber G)

theorem m_13_4_literal : mCore (phiLiteral 13 4) 13 4 = 21 := by decide +kernel
theorem m_13_4_corrected : mCore (phiCorrected 13 4) 13 4 = 21 := by decide +kernel

/-! ## The graph `G13` -/

/-- The 22 edges of `G13`. -/
def edges : List (ℕ × ℕ) := [(0, 6), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (0, 10), (2, 10), (3, 10), (4, 10), (5, 10), (1, 11), (2, 11), (3, 11), (4, 11), (5, 11), (0, 12), (1, 12), (2, 12), (3, 12), (4, 12), (5, 12)]

/-- Adjacency as a Boolean function. -/
def adjB (u v : Fin 13) : Bool :=
  edges.any fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val)

theorem adjB_symm : ∀ u v, adjB u v = adjB v u := by decide +kernel
theorem adjB_irrefl : ∀ u, adjB u u = false := by decide +kernel

/-- The graph `G13`. -/
def G13 : SimpleGraph (Fin 13) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G13.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

theorem G13_bipartite : G13.Colorable 2 :=
  ⟨Coloring.mk (fun v => if v.val < 6 then 0 else 1) (by
    intro u v h
    revert u v
    decide +kernel)⟩

theorem G13_noIsolated : ∀ v, ∃ w, G13.Adj v w := by decide +kernel

theorem G13_degrees : ∑ v, G13.degree v = 44 := by
  simp only [← card_neighborFinset_eq_degree]
  decide +kernel

theorem G13_size : G13.edgeFinset.card = 22 := by
  have := G13.sum_degrees_eq_twice_card_edges
  rw [G13_degrees] at this
  omega

theorem nbr_0 : G13.neighborFinset 0 = {6, 10, 12} := by decide +kernel
theorem nbr_1 : G13.neighborFinset 1 = {7, 11, 12} := by decide +kernel
theorem nbr_2 : G13.neighborFinset 2 = {8, 10, 11, 12} := by decide +kernel
theorem nbr_3 : G13.neighborFinset 3 = {8, 10, 11, 12} := by decide +kernel
theorem nbr_4 : G13.neighborFinset 4 = {9, 10, 11, 12} := by decide +kernel
theorem nbr_5 : G13.neighborFinset 5 = {9, 10, 11, 12} := by decide +kernel
theorem nbr_6 : G13.neighborFinset 6 = {0} := by decide +kernel
theorem nbr_7 : G13.neighborFinset 7 = {1} := by decide +kernel
theorem nbr_8 : G13.neighborFinset 8 = {2, 3} := by decide +kernel
theorem nbr_9 : G13.neighborFinset 9 = {4, 5} := by decide +kernel
theorem nbr_10 : G13.neighborFinset 10 = {0, 2, 3, 4, 5} := by decide +kernel
theorem nbr_11 : G13.neighborFinset 11 = {1, 2, 3, 4, 5} := by decide +kernel
theorem nbr_12 : G13.neighborFinset 12 = {0, 1, 2, 3, 4, 5} := by decide +kernel

/-! ## Domination -/

/-- Every dominating set has at least 4 vertices, and one with exactly 4 contains `0, 1, 8, 9`:
a kernel search over `2¹³` subsets, split by the values of `b10` and `b12` to keep each check
small. -/
theorem search_ff : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11 : Bool,
    (b0 = true ∨ b6 = true ∨ false = true ∨ false = true) →
      (b1 = true ∨ b7 = true ∨ b11 = true ∨ false = true) →
      (b2 = true ∨ b8 = true ∨ false = true ∨ b11 = true ∨ false = true) →
      (b3 = true ∨ b8 = true ∨ false = true ∨ b11 = true ∨ false = true) →
      (b4 = true ∨ b9 = true ∨ false = true ∨ b11 = true ∨ false = true) →
      (b5 = true ∨ b9 = true ∨ false = true ∨ b11 = true ∨ false = true) →
      (b6 = true ∨ b0 = true) →
      (b7 = true ∨ b1 = true) →
      (b8 = true ∨ b2 = true ∨ b3 = true) →
      (b9 = true ∨ b4 = true ∨ b5 = true) →
      (false = true ∨ b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b11 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (false = true ∨ b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      4 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, b11, false] i).toNat ∧
      (∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, b11, false] i).toNat = 4 →
        b0 = true ∧ b1 = true ∧ b8 = true ∧ b9 = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem search_ft : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11 : Bool,
    (b0 = true ∨ b6 = true ∨ false = true ∨ true = true) →
      (b1 = true ∨ b7 = true ∨ b11 = true ∨ true = true) →
      (b2 = true ∨ b8 = true ∨ false = true ∨ b11 = true ∨ true = true) →
      (b3 = true ∨ b8 = true ∨ false = true ∨ b11 = true ∨ true = true) →
      (b4 = true ∨ b9 = true ∨ false = true ∨ b11 = true ∨ true = true) →
      (b5 = true ∨ b9 = true ∨ false = true ∨ b11 = true ∨ true = true) →
      (b6 = true ∨ b0 = true) →
      (b7 = true ∨ b1 = true) →
      (b8 = true ∨ b2 = true ∨ b3 = true) →
      (b9 = true ∨ b4 = true ∨ b5 = true) →
      (false = true ∨ b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b11 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (true = true ∨ b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      4 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, b11, true] i).toNat ∧
      (∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, false, b11, true] i).toNat = 4 →
        b0 = true ∧ b1 = true ∧ b8 = true ∧ b9 = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem search_tf : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11 : Bool,
    (b0 = true ∨ b6 = true ∨ true = true ∨ false = true) →
      (b1 = true ∨ b7 = true ∨ b11 = true ∨ false = true) →
      (b2 = true ∨ b8 = true ∨ true = true ∨ b11 = true ∨ false = true) →
      (b3 = true ∨ b8 = true ∨ true = true ∨ b11 = true ∨ false = true) →
      (b4 = true ∨ b9 = true ∨ true = true ∨ b11 = true ∨ false = true) →
      (b5 = true ∨ b9 = true ∨ true = true ∨ b11 = true ∨ false = true) →
      (b6 = true ∨ b0 = true) →
      (b7 = true ∨ b1 = true) →
      (b8 = true ∨ b2 = true ∨ b3 = true) →
      (b9 = true ∨ b4 = true ∨ b5 = true) →
      (true = true ∨ b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b11 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (false = true ∨ b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      4 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, b11, false] i).toNat ∧
      (∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, b11, false] i).toNat = 4 →
        b0 = true ∧ b1 = true ∧ b8 = true ∧ b9 = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem search_tt : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11 : Bool,
    (b0 = true ∨ b6 = true ∨ true = true ∨ true = true) →
      (b1 = true ∨ b7 = true ∨ b11 = true ∨ true = true) →
      (b2 = true ∨ b8 = true ∨ true = true ∨ b11 = true ∨ true = true) →
      (b3 = true ∨ b8 = true ∨ true = true ∨ b11 = true ∨ true = true) →
      (b4 = true ∨ b9 = true ∨ true = true ∨ b11 = true ∨ true = true) →
      (b5 = true ∨ b9 = true ∨ true = true ∨ b11 = true ∨ true = true) →
      (b6 = true ∨ b0 = true) →
      (b7 = true ∨ b1 = true) →
      (b8 = true ∨ b2 = true ∨ b3 = true) →
      (b9 = true ∨ b4 = true ∨ b5 = true) →
      (true = true ∨ b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b11 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (true = true ∨ b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      4 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, b11, true] i).toNat ∧
      (∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, true, b11, true] i).toNat = 4 →
        b0 = true ∧ b1 = true ∧ b8 = true ∧ b9 = true) := by
  set_option synthInstance.maxHeartbeats 0 in
  set_option synthInstance.maxSize 100000 in
  decide +kernel

theorem search : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool,
    (b0 = true ∨ b6 = true ∨ b10 = true ∨ b12 = true) →
      (b1 = true ∨ b7 = true ∨ b11 = true ∨ b12 = true) →
      (b2 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true ∨ b12 = true) →
      (b3 = true ∨ b8 = true ∨ b10 = true ∨ b11 = true ∨ b12 = true) →
      (b4 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true ∨ b12 = true) →
      (b5 = true ∨ b9 = true ∨ b10 = true ∨ b11 = true ∨ b12 = true) →
      (b6 = true ∨ b0 = true) →
      (b7 = true ∨ b1 = true) →
      (b8 = true ∨ b2 = true ∨ b3 = true) →
      (b9 = true ∨ b4 = true ∨ b5 = true) →
      (b10 = true ∨ b0 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b11 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      (b12 = true ∨ b0 = true ∨ b1 = true ∨ b2 = true ∨ b3 = true ∨ b4 = true ∨ b5 = true) →
      4 ≤ ∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12] i).toNat ∧
      (∑ i, (![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12] i).toNat = 4 →
        b0 = true ∧ b1 = true ∧ b8 = true ∧ b9 = true) := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  cases b10 <;> cases b12
  · exact search_ff b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11
  · exact search_ft b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11
  · exact search_tf b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11
  · exact search_tt b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b11

theorem sum_card {n : ℕ} (S : Finset (Fin n)) : ∑ i, (decide (i ∈ S)).toNat = S.card := by
  have : ∀ i : Fin n, (decide (i ∈ S)).toNat = if i ∈ S then 1 else 0 := by
    intro i; by_cases h : i ∈ S <;> simp [h]
  simp only [this, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]

theorem vec_eq (f : Fin 13 → Bool) : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12] = f := by
  funext i; fin_cases i <;> rfl

theorem dom_facts (S : Finset (Fin 13)) (hS : IsDominatingSet G13 S) :
    4 ≤ S.card ∧ (S.card = 4 → S = {0, 1, 8, 9}) := by
  have hv : ∀ v, v ∈ S ∨ ∃ u ∈ G13.neighborFinset v, u ∈ S := by
    intro v
    rcases hS v with h | ⟨u, hu, hadj⟩
    · exact Or.inl h
    · exact Or.inr ⟨u, (mem_neighborFinset _ _ _).mpr hadj, hu⟩
  have h0 := hv 0
  rw [nbr_0] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h0
  have h1 := hv 1
  rw [nbr_1] at h1
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h1
  have h2 := hv 2
  rw [nbr_2] at h2
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h2
  have h3 := hv 3
  rw [nbr_3] at h3
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h3
  have h4 := hv 4
  rw [nbr_4] at h4
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h4
  have h5 := hv 5
  rw [nbr_5] at h5
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h5
  have h6 := hv 6
  rw [nbr_6] at h6
  simp only [Finset.mem_singleton, exists_eq_left] at h6
  have h7 := hv 7
  rw [nbr_7] at h7
  simp only [Finset.mem_singleton, exists_eq_left] at h7
  have h8 := hv 8
  rw [nbr_8] at h8
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h8
  have h9 := hv 9
  rw [nbr_9] at h9
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h9
  have h10 := hv 10
  rw [nbr_10] at h10
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h10
  have h11 := hv 11
  rw [nbr_11] at h11
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h11
  have h12 := hv 12
  rw [nbr_12] at h12
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left] at h12
  have h := search (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S)) (decide (4 ∈ S)) (decide (5 ∈ S)) (decide (6 ∈ S)) (decide (7 ∈ S)) (decide (8 ∈ S)) (decide (9 ∈ S)) (decide (10 ∈ S)) (decide (11 ∈ S)) (decide (12 ∈ S))
  simp only [decide_eq_true_eq] at h
  obtain ⟨h4, huniq⟩ := h h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rw [vec_eq (fun i => decide (i ∈ S)), sum_card] at h4 huniq
  refine ⟨h4, fun hc => ?_⟩
  obtain ⟨m0, m1, m8, m9⟩ := huniq hc
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rw [hc]; rfl

theorem D0_dom : IsDominatingSet G13 {0, 1, 8, 9} := by
  unfold IsDominatingSet
  decide +kernel

theorem gamma_eq : dominationNumber G13 = 4 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨_, D0_dom, rfl⟩
  · apply le_csInf
    · exact ⟨_, _, D0_dom, rfl⟩
    · rintro k ⟨S, hS, rfl⟩
      exact (dom_facts S hS).1

theorem unique_mds : ∃! D, IsDominatingSet G13 D ∧ D.card = dominationNumber G13 := by
  refine ⟨{0, 1, 8, 9}, ⟨D0_dom, by rw [gamma_eq]; rfl⟩, ?_⟩
  rintro D ⟨hD, hc⟩
  rw [gamma_eq] at hc
  exact (dom_facts D hD).2 hc

/-! ## The counterexample -/

theorem not_kochNarayan (Φ : ℕ → ℕ → ℕ) (hΦ : mCore (Φ 13 4) 13 4 = 21) :
    ¬ KochNarayanConjecture Φ := by
  intro h
  have := h 13 G13 G13_bipartite G13_noIsolated unique_mds (by rw [gamma_eq]; omega)
    (by rw [gamma_eq]; omega)
  rw [gamma_eq, hΦ, G13_size] at this
  omega

/-- **Koch–Narayan Conjecture 1 is false** with `Φ` as printed. -/
theorem not_kochNarayan_literal : ¬ KochNarayanConjecture phiLiteral :=
  not_kochNarayan _ m_13_4_literal

/-- **Koch–Narayan Conjecture 1 is false** with the parenthesised reading of `Φ`. -/
theorem not_kochNarayan_corrected : ¬ KochNarayanConjecture phiCorrected :=
  not_kochNarayan _ m_13_4_corrected

end OpenProblemsLab.KochNarayan
