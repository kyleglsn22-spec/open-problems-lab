import Lab.Farber.Defs
import Lab.Farber.Check0
import Lab.Farber.Check1
import Lab.Farber.Check2
import Lab.Farber.Check3
import Lab.Farber.Check4
import Lab.Farber.Check5
import Lab.Farber.Check6
import Lab.Farber.Check7

/-!
# FB-1: Larson's counterexample to Farber's conjecture (White's conjecture 12(2))

Larson (arXiv 2607.02208, Example 1.4, Theorem 1.5) takes the binary matroid `M` of rank 9 on 18
elements given by the columns of the matrix `larsonMat` below. Group the elements (0-indexed) into the
9 pairs `{2k, 2k+1}`, and let `s(X)` count the pairs that `X` splits. If `X` and its complement are
both bases then `s(X) ∈ {3, 7, 9}`, and a symmetric exchange changes `s` by at most 2. So the
complementary basis pairs with `s = 3` can never reach those with `s = 7`, although all of them have
the same multiset union (the whole ground set).

Here: `s(X) ≠ 3` with `s(X) ≤ 5` and `|X| = 9` forces a circuit of size 4 or 5 inside `X` or `Xᶜ`
(kernel check over all `2^18` subsets, `Check0` ... `Check7`), every circuit in the list is checked to
be dependent, and the two witness pairs are checked to be bases by exhibiting dual vectors.
-/

namespace OpenProblemsLab.Farber

open Set Finset

/-- Larson's 9 × 18 matrix over `𝔽₂` (Example 1.4). -/
def larsonMat : Matrix (Fin 9) (Fin 18) (ZMod 2) :=
  !![0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1;
    1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1]

/-- Column `j` of the matrix. -/
def col (j : Fin 18) : Fin 9 → ZMod 2 := fun r => larsonMat r j

/-- The binary matroid of Example 1.4: independent sets are sets of linearly independent columns. -/
noncomputable def larsonMatroid : Matroid (Fin 18) := vecMatroid (ZMod 2) col

/-! ## Dependent sets -/

theorem circuits_sum_zero : ∀ C ∈ circuits, C.Nodup ∧ C ≠ [] ∧ ∀ r : Fin 9,
    (C.map fun j => larsonMat r j).sum = 0 := by
  decide

theorem not_indep_of_circuit {C : List (Fin 18)} (hC : C ∈ circuits) {X : Set (Fin 18)}
    (hCX : ∀ i ∈ C, i ∈ X) : ¬ larsonMatroid.Indep X := by
  obtain ⟨hnd, hne, hsum⟩ := circuits_sum_zero C hC
  intro hX
  have hI : LinearIndepOn (ZMod 2) col (↑C.toFinset : Set (Fin 18)) :=
    hX.mono (fun i hi => hCX i (by simpa using hi))
  rw [linearIndepOn_finset_iff] at hI
  have h0 : ∑ i ∈ C.toFinset, (1 : ZMod 2) • col i = 0 := by
    funext r
    simp only [one_smul, Finset.sum_apply, Pi.zero_apply, col]
    rw [List.sum_toFinset _ hnd]
    exact hsum r
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil C hne
  exact one_ne_zero (hI (fun _ => 1) h0 i (by simpa using hi))

/-! ## Independent sets and bases -/

/-- Dot product of a dual vector with a column. -/
def dot (w : Fin 9 → ZMod 2) (j : Fin 18) : ZMod 2 := ∑ r, w r * col j r

theorem indep_of_dual (S : Finset (Fin 18)) (w : Fin 18 → Fin 9 → ZMod 2)
    (h : ∀ i ∈ S, ∀ j ∈ S, dot (w i) j = if i = j then 1 else 0) :
    larsonMatroid.Indep (↑S : Set (Fin 18)) := by
  show LinearIndepOn (ZMod 2) col (↑S : Set (Fin 18))
  rw [linearIndepOn_finset_iff]
  intro g hg i hi
  have key : ∑ r, w i r * (∑ j ∈ S, g j • col j) r = g i := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ j ∈ S, ∑ r, w i r * (g j * col j r) = g j * dot (w i) j := by
      intro j _
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl this]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h i hi j hj])]
    simp [hi]
  rw [hg] at key
  simpa using key.symm

theorem ncard_le_nine_of_indep {I : Set (Fin 18)} (hI : larsonMatroid.Indep I) : I.ncard ≤ 9 := by
  classical
  have h : LinearIndependent (ZMod 2) (fun x : I => col x) := hI
  have := h.fintype_card_le_finrank
  rw [Module.finrank_fin_fun] at this
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact this

theorem isBase_of_indep_nine {X : Set (Fin 18)} (hX : larsonMatroid.Indep X) (h9 : X.ncard = 9) :
    larsonMatroid.IsBase X := by
  rw [Matroid.isBase_iff_maximal_indep]
  refine ⟨hX, fun J hJ hXJ => ?_⟩
  have := ncard_le_nine_of_indep hJ
  exact (Set.eq_of_subset_of_ncard_le hXJ (by omega) (Set.toFinite J)).symm.le

/-- Dual vectors for the base `B3`. -/
def wB3 : Fin 18 → Fin 9 → ZMod 2 :=
  ![![0, 1, 0, 1, 1, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0],
    0,
    0,
    0,
    ![1, 0, 0, 0, 1, 0, 1, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 1, 0, 0],
    0,
    0,
    0,
    ![0, 0, 1, 0, 0, 0, 1, 0, 1],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 1],
    0,
    0,
    0]
/-- Dual vectors for the base `B3ᶜ`. -/
def wB3c : Fin 18 → Fin 9 → ZMod 2 :=
  ![0,
    0,
    0,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0, 0, 0],
    0,
    0,
    0,
    ![0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 1, 0, 1, 1, 0, 0],
    ![1, 0, 0, 1, 0, 1, 0, 0, 0],
    0,
    0,
    0,
    ![0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 1, 0, 0, 0, 0, 1, 1],
    ![0, 0, 1, 0, 0, 0, 0, 1, 0]]
/-- Dual vectors for the base `B7`. -/
def wB7 : Fin 18 → Fin 9 → ZMod 2 :=
  ![![1, 1, 0, 1, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    0,
    ![1, 0, 0, 0, 1, 0, 0, 0, 0],
    0,
    ![0, 0, 1, 0, 0, 0, 0, 0, 0],
    0,
    ![0, 0, 1, 0, 0, 1, 0, 0, 0],
    0,
    ![0, 0, 1, 0, 0, 0, 1, 0, 0],
    0,
    ![0, 0, 0, 0, 0, 0, 0, 0, 1],
    0,
    ![0, 0, 0, 0, 0, 0, 0, 1, 1],
    0,
    0,
    0]
/-- Dual vectors for the base `B7ᶜ`. -/
def wB7c : Fin 18 → Fin 9 → ZMod 2 :=
  ![0,
    0,
    0,
    ![0, 0, 0, 1, 0, 0, 0, 0, 0],
    0,
    ![0, 0, 0, 1, 1, 0, 0, 0, 0],
    0,
    ![1, 0, 0, 1, 0, 1, 1, 0, 0],
    0,
    ![1, 0, 0, 1, 0, 0, 1, 0, 0],
    0,
    ![1, 0, 0, 1, 0, 1, 0, 0, 0],
    0,
    ![0, 1, 0, 0, 1, 0, 0, 0, 0],
    0,
    ![0, 1, 0, 0, 1, 0, 0, 1, 0],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![1, 0, 1, 1, 0, 1, 1, 1, 0]]

/-- Larson's basis `{1,2,3,7,8,9,13,14,15}` (here 0-indexed); it splits 3 pairs. -/
def B3 : Finset (Fin 18) := {0, 1, 2, 6, 7, 8, 12, 13, 14}
/-- Its complement. -/
def B3c : Finset (Fin 18) := {3, 4, 5, 9, 10, 11, 15, 16, 17}
/-- Larson's basis `{1,2,3,5,7,9,11,13,15}` (here 0-indexed); it splits 7 pairs. -/
def B7 : Finset (Fin 18) := {0, 1, 2, 4, 6, 8, 10, 12, 14}
/-- Its complement. -/
def B7c : Finset (Fin 18) := {3, 5, 7, 9, 11, 13, 15, 16, 17}

theorem B3_compl : ((B3 : Set (Fin 18)))ᶜ = B3c := by
  ext i; fin_cases i <;> simp [B3, B3c]
theorem B7_compl : ((B7 : Set (Fin 18)))ᶜ = B7c := by
  ext i; fin_cases i <;> simp [B7, B7c]

theorem isBase_B3 : larsonMatroid.IsBase (B3 : Set (Fin 18)) :=
  isBase_of_indep_nine (indep_of_dual B3 wB3 (by decide)) (by rw [Set.ncard_coe_finset]; rfl)
theorem isBase_B3c : larsonMatroid.IsBase (B3c : Set (Fin 18)) :=
  isBase_of_indep_nine (indep_of_dual B3c wB3c (by decide)) (by rw [Set.ncard_coe_finset]; rfl)
theorem isBase_B7 : larsonMatroid.IsBase (B7 : Set (Fin 18)) :=
  isBase_of_indep_nine (indep_of_dual B7 wB7 (by decide)) (by rw [Set.ncard_coe_finset]; rfl)
theorem isBase_B7c : larsonMatroid.IsBase (B7c : Set (Fin 18)) :=
  isBase_of_indep_nine (indep_of_dual B7c wB7c (by decide)) (by rw [Set.ncard_coe_finset]; rfl)

theorem ncard_of_isBase {X : Set (Fin 18)} (hX : larsonMatroid.IsBase X) : X.ncard = 9 := by
  rw [hX.ncard_eq_ncard_of_isBase isBase_B3, Set.ncard_coe_finset]; rfl

/-! ## The split count `s` -/

open Classical in
/-- `s(X)`: the number of pairs `{2k, 2k+1}` that `X` splits. -/
noncomputable def sNum (X : Set (Fin 18)) : ℕ :=
  (Finset.univ.filter fun k : Fin 9 => ¬ (pa k ∈ X ↔ pb k ∈ X)).card

theorem sNum_compl (X : Set (Fin 18)) : sNum Xᶜ = sNum X := by
  unfold sNum
  congr 1
  ext k
  simp [not_iff_not]

theorem sNum_coe (F : Finset (Fin 18)) :
    sNum (F : Set (Fin 18)) = (Finset.univ.filter fun k : Fin 9 => ¬ (pa k ∈ F ↔ pb k ∈ F)).card := by
  unfold sNum
  congr 1
  ext k
  simp

theorem sNum_B3 : sNum (B3 : Set (Fin 18)) = 3 := by rw [sNum_coe]; decide
theorem sNum_B7 : sNum (B7 : Set (Fin 18)) = 7 := by rw [sNum_coe]; decide

/-- The pair containing element `i`. -/
def pairOf (i : Fin 18) : Fin 9 := ⟨i.1 / 2, by omega⟩

theorem eq_pairOf {k : Fin 9} {i : Fin 18} (h : pa k = i ∨ pb k = i) : k = pairOf i := by
  rcases h with h | h
  · subst h; ext; simp [pa, pairOf]
  · subst h; ext; simp [pb, pairOf]; omega

/-- A symmetric exchange changes `s` by at most 2. -/
theorem sNum_exch (X : Set (Fin 18)) (x y : Fin 18) :
    sNum (insert y (X \ {x})) ≤ sNum X + 2 := by
  classical
  unfold sNum
  calc _ ≤ ((Finset.univ.filter fun k : Fin 9 => ¬ (pa k ∈ X ↔ pb k ∈ X)) ∪ {pairOf x, pairOf y}).card := by
        apply Finset.card_le_card
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hx : pa k = x ∨ pb k = x
        · exact Or.inr (Or.inl (eq_pairOf hx))
        by_cases hy : pa k = y ∨ pb k = y
        · exact Or.inr (Or.inr (eq_pairOf hy))
        push Not at hx hy
        left
        simpa [Set.mem_insert_iff, Set.mem_sdiff, hx.1, hx.2, hy.1, hy.2] using hk
    _ ≤ _ + ({pairOf x, pairOf y} : Finset (Fin 9)).card := Finset.card_union_le _ _
    _ ≤ _ := by
        have := Finset.card_le_two (a := pairOf x) (b := pairOf y)
        omega

/-! ## Bridge to the kernel check -/

theorem goodB_all (b : Fin 18 → Bool) : on18 goodB b = true := by
  unfold on18
  generalize b 0 = x0, b 1 = x1, b 2 = x2
  cases x0 <;> cases x1 <;> cases x2
  exacts [check0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, check1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    check2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, check3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    check4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, check5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
    check6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, check7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]

theorem listSum_eq_ncard (X : Set (Fin 18)) [DecidablePred (· ∈ X)] :
    ((List.finRange 18).map fun i => (decide (i ∈ X)).toNat).sum = X.ncard := by
  rw [← Fin.sum_univ_def, Set.ncard_eq_toFinset_card']
  have hX : X.toFinset = Finset.univ.filter (· ∈ X) := by ext; simp
  rw [hX, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ X <;> simp [h]

theorem listSum_eq_sNum (X : Set (Fin 18)) [DecidablePred (· ∈ X)] :
    ((List.finRange 9).map fun k => (decide (pa k ∈ X) != decide (pb k ∈ X)).toNat).sum = sNum X := by
  rw [← Fin.sum_univ_def, sNum, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : pa k ∈ X <;> by_cases h2 : pb k ∈ X <;> simp [h1, h2]

/-- The kernel check, read on sets: a 9-set with `s ≤ 5`, `s ≠ 3` contains a listed circuit or its
complement does. -/
theorem circuit_of_sNum (X : Set (Fin 18)) (h9 : X.ncard = 9) (h5 : sNum X ≤ 5) (h3 : sNum X ≠ 3) :
    ∃ C ∈ circuits, (∀ i ∈ C, i ∈ X) ∨ (∀ i ∈ C, i ∉ X) := by
  classical
  have key := goodB_all (fun i => decide (i ∈ X))
  have e : on18 goodB (fun i => decide (i ∈ X)) =
      (!(on18 cntE (fun i => decide (i ∈ X)) == 9 &&
          decide (on18 sE (fun i => decide (i ∈ X)) ≤ 5) &&
          on18 sE (fun i => decide (i ∈ X)) != 3) ||
        on18 circE (fun i => decide (i ∈ X))) := rfl
  rw [e, cntE_eq, sE_eq, circE_eq, listSum_eq_ncard, listSum_eq_sNum, h9] at key
  simp only [List.any_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not] at key
  simpa [h5, h3] using key

/-! ## The invariant and the main theorem -/

/-- Pairs `{X, Xᶜ}` of complementary bases with `s(X) = 3`. -/
def Inv (p : Sym2 (Set (Fin 18))) : Prop :=
  ∃ X : Set (Fin 18), p = s(X, Xᶜ) ∧ larsonMatroid.IsBase X ∧ larsonMatroid.IsBase Xᶜ ∧ sNum X = 3

theorem inv_step_aux (X : Set (Fin 18))
    (hs : sNum X = 3) (x : Fin 18) (hx : x ∈ X) (y : Fin 18) (hy : y ∈ Xᶜ)
    (h1 : larsonMatroid.IsBase (insert y (X \ {x})))
    (h2 : larsonMatroid.IsBase (insert x (Xᶜ \ {y}))) :
    Inv s(insert y (X \ {x}), insert x (Xᶜ \ {y})) := by
  set X' := insert y (X \ {x})
  have hc : insert x (Xᶜ \ {y}) = X'ᶜ := by
    ext i
    simp only [X', Set.mem_insert_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_singleton_iff] at hy ⊢
    by_cases hix : i = x
    · subst hix; simp [hx]; intro h; exact hy (h ▸ hx)
    by_cases hiy : i = y
    · subst hiy; simp [hix, hy]
    simp [hix, hiy]
  rw [hc] at h2 ⊢
  refine ⟨X', rfl, h1, h2, ?_⟩
  by_contra hne
  have h5 : sNum X' ≤ 5 := by
    have := sNum_exch X x y
    rw [hs] at this
    exact this
  obtain ⟨C, hC, hin | hout⟩ := circuit_of_sNum X' (ncard_of_isBase h1) h5 hne
  · exact not_indep_of_circuit hC hin h1.indep
  · exact not_indep_of_circuit hC (fun i hi => hout i hi) h2.indep

theorem inv_step {p q : Sym2 (Set (Fin 18))} (hp : Inv p) (h : SymmExchStep larsonMatroid p q) :
    Inv q := by
  obtain ⟨X, rfl, -, -, hs⟩ := hp
  obtain ⟨B₁, B₂, x, hx, y, hy, hpe, h1, h2, rfl⟩ := h
  rcases Sym2.eq_iff.1 hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact inv_step_aux X hs x hx y hy h1 h2
  · have := inv_step_aux Xᶜ (by rwa [sNum_compl]) x hx y
      (by rwa [compl_compl]) h1 (by rwa [compl_compl])
    rwa [compl_compl] at this

/-- Larson's matroid violates Farber's conjecture. -/
theorem not_farberProperty : ¬ FarberProperty larsonMatroid := by
  intro hF
  have hreach := hF B3 B3c B7 B7c isBase_B3 isBase_B3c isBase_B7 isBase_B7c (by
    intro e
    fin_cases e <;> simp [B3, B3c, B7, B7c])
  have hinv : Inv s((B7 : Set (Fin 18)), (B7c : Set (Fin 18))) := by
    refine Relation.ReflTransGen.head_induction_on (motive := fun p _ => Inv p → _) hreach
      (fun h => h) (fun hab _ ih h => ih (inv_step h hab)) ?_
    exact ⟨B3, by rw [B3_compl], isBase_B3, by rw [B3_compl]; exact isBase_B3c, sNum_B3⟩
  obtain ⟨X, hX, -, -, hs⟩ := hinv
  rcases Sym2.eq_iff.1 hX with ⟨h, -⟩ | ⟨-, h⟩
  · rw [← h, sNum_B7] at hs; exact absurd hs (by norm_num)
  · rw [← B7_compl] at h
    rw [← h, sNum_compl, sNum_B7] at hs; exact absurd hs (by norm_num)

/-- Farber's conjecture (White's Conjecture 12(2) for two bases) is false. -/
theorem not_farberConjecture : ¬ FarberConjecture := fun h =>
  not_farberProperty (h (Fin 18) larsonMatroid inferInstance)

end OpenProblemsLab.Farber
