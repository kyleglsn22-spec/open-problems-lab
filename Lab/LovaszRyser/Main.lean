import Mathlib

/-!
# LOV-1: Lovász's 1975 conjecture fails for r = 3 (generalized Petersen graph GP(11, 2))

**Conjecture (Lovász 1975).** Every `r`-partite `r`-uniform hypergraph with at least one edge has
`r - 1` vertices whose deletion reduces the matching number. (It implies Ryser's conjecture
`τ ≤ (r - 1) ν`.)

Clow, Haxell and Mohar (arXiv:2505.05339, Combinatorica) disproved it for `r = 3` with the line
hypergraph of the 102-vertex Biggs–Smith graph. Abiad, Garbe, Povill and Spiegel (arXiv:2506.21286)
found an infinite family `GP(5k + 11, 2)`; the smallest member is the 22-vertex generalized Petersen
graph `GP(11, 2)`. This file checks that member in Lean.

The line hypergraph `L` of `GP(11, 2)` has the 33 edges of the graph as vertices and the 22 vertex
stars as (3-element) edges. It is 3-partite because `GP(11, 2)` is 3-edge-colourable. A matching of
`L` is a family of stars at pairwise non-adjacent vertices, so `ν(L) = α(GP(11, 2)) = 8`. For every
choice of two vertices of `L` (two edges of the graph) some maximum independent set avoids all four
endpoints, so deleting them leaves `ν = 8`.

* `α ≤ 8`: every vertex lies in exactly 5 of the 11 "5-rung segments", and each segment (10
  vertices) has independence number at most 4 (kernel check), so `5 α ≤ 44`.
* The 71 independent 8-sets in `cands` cover every pair of edges (kernel check).
-/

namespace OpenProblemsLab.LovaszRyser

open Finset

/-! ### Hypergraph notions -/

/-- `E` is an `r`-partite `r`-uniform hypergraph on `Fin m`: some map to `Fin r` puts exactly
one vertex of each edge in each part. -/
def IsPartiteUniform {m : ℕ} (r : ℕ) (E : Finset (Finset (Fin m))) : Prop :=
  ∃ f : Fin m → Fin r, ∀ e ∈ E, e.card = r ∧ e.image f = univ

/-- The matching number: the largest number of pairwise disjoint edges. -/
noncomputable def matchingNumber {m : ℕ} (E : Finset (Finset (Fin m))) : ℕ := by
  classical
  exact (E.powerset.filter fun M : Finset (Finset (Fin m)) =>
    (↑M : Set (Finset (Fin m))).PairwiseDisjoint id).sup Finset.card

/-- Deleting a set `S` of vertices removes every edge that meets it. -/
def deleteVerts {m : ℕ} (E : Finset (Finset (Fin m))) (S : Finset (Fin m)) :
    Finset (Finset (Fin m)) :=
  E.filter fun e => Disjoint e S

/-- **Lovász's conjecture for `r = 3`**: every 3-partite 3-uniform hypergraph with an edge has a
set of at most 2 vertices whose deletion reduces the matching number. (Allowing fewer than 2
vertices only weakens the conjecture.) -/
def LovaszConjecture3 : Prop :=
  ∀ (m : ℕ) (E : Finset (Finset (Fin m))), IsPartiteUniform 3 E → E.Nonempty →
    ∃ S : Finset (Fin m), S.card ≤ 2 ∧ matchingNumber (deleteVerts E S) < matchingNumber E

/-! ### `GP(11, 2)` and its line hypergraph -/

/-- The 33 edges of `GP(11, 2)`: outer vertices `0..10` (`aⱼ = j`), inner vertices `11..21`
(`bⱼ = 11 + j`). Edge `3j` is `aⱼaⱼ₊₁`, edge `3j + 1` is `bⱼbⱼ₊₂`, edge `3j + 2` is the spoke
`aⱼbⱼ` (indices mod 11). -/
def ge (i : Fin 33) : Fin 22 × Fin 22 :=
  let j := i.val / 3
  if i.val % 3 = 0 then (⟨j, by omega⟩, ⟨(j + 1) % 11, by omega⟩)
  else if i.val % 3 = 1 then (⟨11 + j, by omega⟩, ⟨11 + (j + 2) % 11, by omega⟩)
  else (⟨j, by omega⟩, ⟨11 + j, by omega⟩)

/-- Adjacency in `GP(11, 2)`. -/
def gAdj (u v : Fin 22) : Prop := ∃ i : Fin 33, ge i = (u, v) ∨ ge i = (v, u)

instance : DecidableRel gAdj := fun _ _ => inferInstanceAs (Decidable (∃ _, _))

/-- The star of a vertex: the edges containing it. -/
def star (v : Fin 22) : Finset (Fin 33) := univ.filter fun i => (ge i).1 = v ∨ (ge i).2 = v

/-- The line hypergraph of `GP(11, 2)`. -/
def L : Finset (Finset (Fin 33)) := univ.image star

/-- A proper 3-edge-colouring (Tait colouring) of `GP(11, 2)`. -/
def col : Fin 33 → Fin 3 := fun i => [0, 0, 1, 1, 0, 2, 0, 1, 2, 1, 1, 2, 0, 0, 2, 1, 0, 2, 0, 1, 2, 1, 1, 2, 2, 2, 0, 1, 2, 0, 2, 1, 0].getD i.val 0

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem star_partite : ∀ v, (star v).card = 3 ∧ (star v).image col = univ := by decide +kernel

theorem L_partite : IsPartiteUniform 3 L := by
  refine ⟨col, ?_⟩
  intro e he
  obtain ⟨v, -, rfl⟩ := mem_image.mp he
  exact star_partite v

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem star_inj : ∀ u v, star u = star v → u = v := by decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem adj_of_not_disjoint : ∀ u v, u ≠ v → Disjoint (star u) (star v) → ¬ gAdj u v := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem disjoint_of_indep : ∀ u v, u ≠ v → ¬ gAdj u v → Disjoint (star u) (star v) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gAdj_irrefl : ∀ u, ¬ gAdj u u := by decide +kernel

/-! ### Independence number at most 8 -/

/-- The segment of five consecutive rungs `i, …, i + 4` (10 vertices). -/
def seg (i : Fin 11) : Finset (Fin 22) :=
  univ.filter fun v => (v.val % 11 + 11 - i.val) % 11 < 5

set_option maxRecDepth 100000 in
theorem seg_count : ∀ v : Fin 22, (univ.filter fun i : Fin 11 => v ∈ seg i).card = 5 := by
  decide +kernel

/-- Independent sets. -/
def Indep (C : Finset (Fin 22)) : Prop := ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ¬ gAdj u v

/-- The `k`-th vertex of segment `i`: `aᵢ₊ₖ` for `k < 5`, `bᵢ₊ₖ₋₅` for `k ≥ 5`. -/
def pv (i : Fin 11) (k : Fin 10) : Fin 22 :=
  if k.val < 5 then ⟨(i.val + k.val) % 11, by omega⟩
  else ⟨11 + (i.val + k.val - 5) % 11, by omega⟩

/-- The 12 edges of the segment pattern: `a₀a₁ … a₃a₄`, `b₀b₂, b₁b₃, b₂b₄`, `aₖbₖ`. -/
def pattern : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (5, 7), (6, 8), (7, 9), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

set_option maxRecDepth 100000 in
theorem pv_adj : ∀ i, ∀ e ∈ pattern, gAdj (pv i e.1) (pv i e.2) := by decide +kernel

set_option maxRecDepth 100000 in
theorem pv_inj : ∀ i k l, pv i k = pv i l → k = l := by decide +kernel

set_option maxRecDepth 100000 in
theorem pv_surj : ∀ i, ∀ v ∈ seg i, ∃ k, pv i k = v := by decide +kernel

/-- The segment pattern (a 10-vertex graph) has independence number at most 4. -/
theorem pattern_bound : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool,
    (x0 && x1) = false → (x1 && x2) = false → (x2 && x3) = false → (x3 && x4) = false →
    (x5 && x7) = false → (x6 && x8) = false → (x7 && x9) = false → (x0 && x5) = false →
    (x1 && x6) = false → (x2 && x7) = false → (x3 && x8) = false → (x4 && x9) = false →
    x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat + x6.toNat + x7.toNat +
      x8.toNat + x9.toNat ≤ 4 := by decide +kernel

theorem seg_bound (i : Fin 11) (T : Finset (Fin 22)) (hT : T ⊆ seg i) (hind : Indep T) :
    T.card ≤ 4 := by
  classical
  set K := univ.filter fun k : Fin 10 => pv i k ∈ T
  have hsub : T ⊆ K.image (pv i) := by
    intro v hv
    obtain ⟨k, rfl⟩ := pv_surj i v (hT hv)
    exact mem_image.mpr ⟨k, by simp [K, hv], rfl⟩
  have hK : K.card = ∑ k : Fin 10, (decide (pv i k ∈ T)).toNat := by
    rw [card_filter]; exact sum_congr rfl fun k _ => by by_cases h : pv i k ∈ T <;> simp [h]
  have cl : ∀ e ∈ pattern, (decide (pv i e.1 ∈ T) && decide (pv i e.2 ∈ T)) = false := by
    intro e he
    have hadj := pv_adj i e he
    have hne : pv i e.1 ≠ pv i e.2 := fun h => gAdj_irrefl _ (h ▸ hadj)
    by_contra hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_false] at hc
    exact hind _ hc.1 _ hc.2 hne hadj
  simp only [pattern, List.mem_cons, forall_eq_or_imp,
    List.not_mem_nil, false_imp_iff, imp_true_iff, and_true] at cl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := cl
  have hb := pattern_bound (decide (pv i 0 ∈ T)) (decide (pv i 1 ∈ T)) (decide (pv i 2 ∈ T))
    (decide (pv i 3 ∈ T)) (decide (pv i 4 ∈ T)) (decide (pv i 5 ∈ T)) (decide (pv i 6 ∈ T))
    (decide (pv i 7 ∈ T)) (decide (pv i 8 ∈ T)) (decide (pv i 9 ∈ T))
    c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12
  have hsum : ∑ k : Fin 10, (decide (pv i k ∈ T)).toNat ≤ 4 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, add_zero]
    omega
  calc T.card ≤ (K.image (pv i)).card := card_le_card hsub
    _ ≤ K.card := card_image_le
    _ = _ := hK
    _ ≤ 4 := hsum

theorem indep_card_le (C : Finset (Fin 22)) (hC : Indep C) : C.card ≤ 8 := by
  have hseg : ∀ i, (C ∩ seg i).card ≤ 4 := fun i =>
    seg_bound i (C ∩ seg i) inter_subset_right
      (fun u hu v hv => hC u (mem_inter.mp hu).1 v (mem_inter.mp hv).1)
  have hsum : ∑ i : Fin 11, (C ∩ seg i).card = 5 * C.card := by
    calc ∑ i : Fin 11, (C ∩ seg i).card
        = ∑ i : Fin 11, ∑ v ∈ C, if v ∈ seg i then 1 else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [show C ∩ seg i = C.filter (· ∈ seg i) by ext; simp, card_filter]
      _ = ∑ v ∈ C, ∑ i : Fin 11, if v ∈ seg i then 1 else 0 := sum_comm
      _ = ∑ v ∈ C, 5 := by
          refine sum_congr rfl fun v _ => ?_
          rw [← card_filter, seg_count v]
      _ = 5 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have : ∑ i : Fin 11, (C ∩ seg i).card ≤ ∑ _i : Fin 11, 4 := sum_le_sum fun i _ => hseg i
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  omega

/-! ### Matching numbers -/

theorem matchingNumber_L_le : matchingNumber L ≤ 8 := by
  classical
  unfold matchingNumber
  apply Finset.sup_le
  intro M hM
  rw [mem_filter, mem_powerset] at hM
  obtain ⟨hML, hdisj⟩ := hM
  set C := univ.filter fun v => star v ∈ M
  have hMC : M = C.image star := by
    ext e
    constructor
    · intro he
      obtain ⟨v, -, rfl⟩ := mem_image.mp (hML he)
      exact mem_image.mpr ⟨v, by simp [C, he], rfl⟩
    · intro he
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hv).2
  have hinj : Set.InjOn star C := fun u _ v _ h => star_inj u v h
  rw [hMC, card_image_of_injOn hinj]
  apply indep_card_le
  intro u hu v hv huv
  apply adj_of_not_disjoint u v huv
  exact hdisj (mem_filter.mp hu).2 (mem_filter.mp hv).2
    (fun h => huv (star_inj u v h))

/-- 71 maximum independent sets of `GP(11, 2)`; together they avoid every pair of edges. -/
def cands : List (List (Fin 22)) :=
  [[0, 2, 4, 6, 8, 12, 16, 20],
    [0, 3, 5, 7, 9, 13, 17, 21],
    [1, 5, 10, 11, 14, 15, 18, 19],
    [1, 3, 8, 13, 16, 17, 20, 21],
    [2, 6, 9, 11, 12, 15, 18, 19],
    [1, 4, 7, 10, 13, 14, 17, 20],
    [0, 3, 7, 9, 12, 15, 16, 19],
    [0, 4, 6, 8, 13, 14, 18, 21],
    [3, 5, 8, 10, 11, 12, 17, 18],
    [2, 5, 7, 9, 11, 14, 15, 21],
    [0, 2, 4, 9, 14, 17, 18, 21],
    [4, 6, 10, 12, 13, 16, 19, 20],
    [1, 3, 6, 8, 10, 11, 15, 16],
    [1, 3, 5, 7, 10, 13, 19, 20],
    [0, 2, 5, 7, 14, 15, 19, 20],
    [1, 4, 7, 9, 11, 16, 17, 21],
    [1, 5, 8, 10, 13, 14, 17, 18],
    [2, 4, 7, 10, 11, 12, 16, 19],
    [0, 2, 5, 8, 14, 17, 20, 21],
    [1, 3, 6, 8, 11, 15, 18, 21],
    [0, 3, 5, 9, 12, 13, 17, 18],
    [1, 3, 5, 7, 10, 15, 19, 20],
    [1, 3, 6, 9, 11, 15, 16, 21],
    [1, 4, 6, 9, 11, 14, 18, 19],
    [2, 5, 8, 10, 11, 14, 15, 18],
    [0, 2, 6, 8, 14, 15, 20, 21],
    [0, 3, 6, 12, 13, 16, 19, 20],
    [1, 4, 6, 9, 13, 14, 18, 21],
    [2, 4, 8, 10, 12, 16, 17, 20],
    [0, 2, 4, 6, 9, 12, 16, 19],
    [0, 2, 4, 7, 16, 17, 20, 21],
    [1, 4, 7, 9, 13, 14, 17, 21],
    [2, 5, 7, 10, 11, 12, 15, 19],
    [0, 2, 4, 6, 8, 14, 18, 21],
    [0, 2, 5, 7, 14, 15, 20, 21],
    [0, 2, 5, 8, 14, 15, 20, 21],
    [0, 2, 6, 8, 15, 16, 20, 21],
    [0, 2, 7, 9, 12, 15, 16, 19],
    [0, 3, 5, 8, 12, 13, 17, 18],
    [0, 3, 5, 8, 12, 13, 17, 20],
    [0, 3, 5, 9, 12, 13, 18, 19],
    [0, 3, 6, 8, 12, 13, 16, 20],
    [0, 3, 6, 8, 15, 16, 20, 21],
    [0, 3, 6, 9, 12, 13, 18, 19],
    [0, 4, 6, 9, 12, 13, 18, 19],
    [0, 4, 6, 9, 13, 14, 18, 19],
    [0, 5, 7, 9, 13, 14, 17, 21],
    [1, 3, 5, 7, 9, 11, 15, 19],
    [1, 3, 5, 7, 13, 17, 20, 21],
    [1, 3, 6, 8, 11, 15, 16, 21],
    [1, 3, 6, 8, 15, 16, 20, 21],
    [1, 3, 7, 9, 11, 15, 16, 21],
    [1, 3, 7, 9, 11, 16, 17, 21],
    [1, 4, 6, 8, 10, 13, 16, 20],
    [1, 4, 6, 9, 13, 14, 18, 19],
    [1, 4, 6, 10, 13, 14, 18, 19],
    [1, 4, 6, 10, 13, 14, 19, 20],
    [1, 4, 7, 10, 13, 14, 19, 20],
    [1, 5, 7, 10, 13, 14, 19, 20],
    [1, 5, 7, 10, 14, 15, 19, 20],
    [1, 6, 8, 10, 11, 14, 15, 18],
    [2, 4, 6, 8, 11, 14, 18, 21],
    [2, 4, 7, 9, 11, 12, 16, 17],
    [2, 4, 7, 9, 11, 16, 17, 21],
    [2, 4, 7, 10, 11, 12, 16, 17],
    [2, 4, 8, 10, 11, 12, 16, 17],
    [2, 4, 8, 10, 11, 12, 17, 18],
    [2, 5, 7, 10, 14, 15, 19, 20],
    [2, 5, 8, 10, 11, 12, 17, 18],
    [3, 5, 7, 9, 11, 12, 15, 19],
    [3, 5, 8, 10, 12, 13, 17, 18]]

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem cands_good : ∀ l ∈ cands, l.Nodup ∧ l.length = 8 ∧
    ∀ u ∈ l, ∀ v ∈ l, u ≠ v → ¬ gAdj u v := by decide +kernel

/-- Does the list `l` avoid all endpoints of the edges `i` and `j`? -/
def avoids (i j : Fin 33) (l : List (Fin 22)) : Bool :=
  l.all fun v => (ge i).1 != v && (ge i).2 != v && (ge j).1 != v && (ge j).2 != v

set_option maxRecDepth 100000 in
theorem cover_check :
    ((List.finRange 33).all fun i => (List.finRange 33).all fun j => cands.any (avoids i j)) =
      true := by
  decide +kernel

theorem cands_cover (i j : Fin 33) : ∃ l ∈ cands,
    ∀ v ∈ l, (ge i).1 ≠ v ∧ (ge i).2 ≠ v ∧ (ge j).1 ≠ v ∧ (ge j).2 ≠ v := by
  have h := cover_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨l, hl, hav⟩ := List.any_eq_true.mp (h i j)
  refine ⟨l, hl, fun v hv => ?_⟩
  have := List.all_eq_true.mp hav v hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem matchingNumber_delete_ge (i j : Fin 33) :
    8 ≤ matchingNumber (deleteVerts L {i, j}) := by
  classical
  obtain ⟨l, hl, hav'⟩ := cands_cover i j
  obtain ⟨hnd, hlen, hind'⟩ := cands_good l hl
  set I := l.toFinset
  have hcard : I.card = 8 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hind : Indep I := fun u hu v hv => hind' u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv)
  have hav : ∀ v ∈ I, (ge i).1 ≠ v ∧ (ge i).2 ≠ v ∧ (ge j).1 ≠ v ∧ (ge j).2 ≠ v :=
    fun v hv => hav' v (List.mem_toFinset.mp hv)
  have hinj : Set.InjOn star I := fun u _ v _ h => star_inj u v h
  unfold matchingNumber
  calc 8 = (I.image star).card := by rw [card_image_of_injOn hinj, hcard]
    _ ≤ _ := by
      apply Finset.le_sup (f := card)
      rw [mem_filter, mem_powerset]
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨v, hv, rfl⟩ := mem_image.mp he
        obtain ⟨h1, h2, h3, h4⟩ := hav v hv
        refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ v), ?_⟩
        rw [Finset.disjoint_left]
        intro k hk hkS
        simp only [star, mem_filter, mem_univ, true_and] at hk
        rcases mem_insert.mp hkS with rfl | hk'
        · rcases hk with h | h <;> simp_all
        · rw [mem_singleton] at hk'
          subst hk'
          rcases hk with h | h <;> simp_all
      · intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        have huv : u ≠ v := fun h => hxy (h ▸ rfl)
        exact disjoint_of_indep u v huv (hind u hu v hv huv)

/-- **Lovász's conjecture is false for `r = 3`**: in the line hypergraph of `GP(11, 2)` no set of
at most two vertices reduces the matching number. -/
theorem not_lovaszConjecture3 : ¬ LovaszConjecture3 := by
  intro h
  obtain ⟨S, hS, hlt⟩ := h 33 L L_partite ⟨star 0, mem_image_of_mem _ (mem_univ 0)⟩
  -- `S ⊆ {i, j}` for some `i, j`
  obtain ⟨i, j, hij⟩ : ∃ i j : Fin 33, S ⊆ {i, j} := by
    rcases Nat.lt_or_ge S.card 1 with h0 | h1
    · have hS0 : S = ∅ := card_eq_zero.mp (by omega)
      exact ⟨0, 0, by simp [hS0]⟩
    rcases Nat.lt_or_ge S.card 2 with h1' | h2
    · obtain ⟨a, ha⟩ := card_eq_one.mp (show S.card = 1 by omega)
      exact ⟨a, a, by simp [ha]⟩
    · obtain ⟨a, b, -, hab⟩ := card_eq_two.mp (show S.card = 2 by omega)
      exact ⟨a, b, hab.le⟩
  have mono : matchingNumber (deleteVerts L {i, j}) ≤ matchingNumber (deleteVerts L S) := by
    classical
    unfold matchingNumber
    apply Finset.sup_mono
    apply filter_subset_filter
    apply powerset_mono.mpr
    intro e he
    simp only [deleteVerts, mem_filter] at he ⊢
    exact ⟨he.1, Finset.disjoint_of_subset_right hij he.2⟩
  have := matchingNumber_delete_ge i j
  have := matchingNumber_L_le
  omega

end OpenProblemsLab.LovaszRyser
