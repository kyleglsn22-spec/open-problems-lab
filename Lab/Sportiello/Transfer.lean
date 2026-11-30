import Lab.Sportiello.Link

/-!
# From permutation counts to the pruned enumerator

`countA band = pcount okA gA 7 []` and `countB band = pcount okJ gJ 7 []`, where `okA`, `okJ`
are necessary conditions checked on each new entry, so the kernel only explores live branches.
-/

namespace OpenProblemsLab.Sportiello

open Finset

theorem card_perm_filter {n : ℕ} (P : (Fin n → Fin n) → Prop) [DecidablePred P] :
    (univ.filter fun σ : Equiv.Perm (Fin n) => P σ).card =
      (univ.filter fun f : Fin n → Fin n => Function.Bijective f ∧ P f).card := by
  classical
  refine Finset.card_nbij' (fun σ => ⇑σ)
    (fun f => if h : Function.Bijective f then Equiv.ofBijective f h else 1) ?_ ?_ ?_ ?_
  · intro σ hσ; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
    exact ⟨σ.bijective, hσ⟩
  · intro f hf; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    rw [dif_pos hf.1]; exact hf.2
  · intro σ _; simp only [dif_pos σ.bijective]; ext; rfl
  · intro f hf; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
    simp only [dif_pos hf.1]; rfl

theorem card_perm_prod_filter {n : ℕ} (P : (Fin n → Fin n) → (Fin n → Bool) → Prop)
    [∀ f c, Decidable (P f c)] :
    (univ.filter fun p : Equiv.Perm (Fin n) × (Fin n → Bool) => P p.1 p.2).card =
      (univ.filter fun p : (Fin n → Fin n) × (Fin n → Bool) =>
        Function.Bijective p.1 ∧ P p.1 p.2).card := by
  classical
  refine Finset.card_nbij' (fun p => (⇑p.1, p.2))
    (fun p => (if h : Function.Bijective p.1 then Equiv.ofBijective p.1 h else 1, p.2))
    ?_ ?_ ?_ ?_
  · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨p.1.bijective, hp⟩
  · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
    rw [dif_pos hp.1]; exact hp.2
  · intro p _; simp only [dif_pos p.1.bijective]; ext <;> rfl
  · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp only [dif_pos hp.1]; rfl

/-- Leaf weight for `A`. -/
def gA (L : List (Fin 7)) : ℕ :=
  if (decide (L.length = 7) && injB (fL L) && shapeB (fL L) && !has123B (fL L)) = true then 1 else 0

theorem getD_ofFn7 {β : Type*} (F : Fin 7 → β) (d : β) (i : Fin 7) :
    (List.ofFn F).getD i d = F i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl

theorem getD_append_lt {β : Type*} (acc l : List β) (d : β) (i : ℕ) (hi : i < acc.length) :
    (acc ++ l).getD i d = acc.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem getD_append_eq {β : Type*} (acc l : List β) (a d : β) :
    (acc ++ a :: l).getD acc.length d = a := by
  simp [List.getD_eq_getElem?_getD]

/-! ## `A` -/

/-- Pruning for `A`: `okP`, and the new entry is not the top of a 123-pattern with crosses in the band. -/
def okA (acc : List (Fin 7)) (a : Fin 7) : Bool :=
  okP acc a && !((List.range acc.length).any fun i => (List.range acc.length).any fun k =>
    i < k && acc.getD i 0 < acc.getD k 0 && acc.getD k 0 < a && bandN acc.length (acc.getD i 0) &&
      bandN i a)

theorem gA_H (acc : List (Fin 7)) (a : Fin 7) (l : List (Fin 7)) (h : okA acc a = false) :
    gA (acc ++ a :: l) = 0 := by
  unfold gA; split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hlen, hinj⟩, hsh⟩, h123⟩ := hc
    have hok := okP_of acc l a hlen hinj hsh
    have hj : acc.length < 7 := by simp at hlen; omega
    simp only [okA, hok, Bool.true_and, Bool.not_eq_false', List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨i, hi, k, hk, ⟨⟨⟨⟨hik, h1⟩, h2⟩, h3⟩, h4⟩⟩ := h
    have hfi : fL (acc ++ a :: l) ⟨i, by omega⟩ = acc.getD i 0 := getD_append_lt _ _ _ _ hi
    have hfk : fL (acc ++ a :: l) ⟨k, by omega⟩ = acc.getD k 0 := getD_append_lt _ _ _ _ hk
    have hfj : fL (acc ++ a :: l) ⟨acc.length, hj⟩ = a := getD_append_eq _ _ _ _
    have : has123B (fL (acc ++ a :: l)) = true := by
      rw [has123B_iff]
      refine ⟨⟨i, by omega⟩, ⟨k, by omega⟩, ⟨acc.length, hj⟩, Fin.mk_lt_mk.2 hik,
        Fin.mk_lt_mk.2 hk, ?_, ?_, ?_, ?_⟩
      · rw [hfi, hfk]; exact h1
      · rw [hfk, hfj]; exact h2
      · rw [hfi, mem_band']; exact h3
      · rw [hfj, mem_band']; exact h4
    rw [this] at h123; exact absurd h123 (by decide)
  · rfl

theorem countA_band : countA band = pcount okA gA 7 [] := by
  classical
  rw [← sum_ofFn_eq_pcount okA gA gA_H]
  unfold countA
  rw [card_perm_filter (fun f => InShape band f ∧ ¬ Has123 band f), card_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [gA, fL_ofFn, List.length_ofFn, ← Finite.injective_iff_bijective, ← injB_iff,
    ← shapeB_iff, ← has123B_iff]
  by_cases h1 : injB f <;> by_cases h2 : shapeB f <;> by_cases h3 : has123B f <;> simp [h1, h2, h3]


/-! ## `B`, enumerating the permutation and the colouring together -/

/-- The permutation part of a list of (value, colour) pairs. -/
def fJ (L : List (Fin 7 × Bool)) : Fin 7 → Fin 7 := fun i => (L.getD i (0, false)).1

/-- The colouring part of a list of (value, colour) pairs. -/
def cJ (L : List (Fin 7 × Bool)) : Fin 7 → Bool := fun i => (L.getD i (0, false)).2

/-- Leaf weight for `B`. -/
def gJ (L : List (Fin 7 × Bool)) : ℕ :=
  if (decide (L.length = 7) && injB (fJ L) && shapeB (fJ L) && !redB (fJ L) (cJ L) &&
    !blueB (fJ L) (cJ L)) = true then 1 else 0

/-- Pruning for `B`: `okP` on the values, and the new entry forms no red and no blue pair with an
earlier entry. -/
def okJ (acc : List (Fin 7 × Bool)) (x : Fin 7 × Bool) : Bool :=
  okP (acc.map Prod.fst) x.1 && !((List.range acc.length).any fun i =>
    (acc.getD i (0, false)).1 < x.1 &&
      (((acc.getD i (0, false)).2 && x.2 && bandN i x.1) ||
        (!(acc.getD i (0, false)).2 && !x.2 && bandN acc.length (acc.getD i (0, false)).1)))

theorem fL_map_fst (L : List (Fin 7 × Bool)) : fL (L.map Prod.fst) = fJ L := by
  funext i
  simp only [fL, fJ, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[(i : ℕ)]? <;> rfl

theorem gJ_H (acc : List (Fin 7 × Bool)) (x : Fin 7 × Bool) (l : List (Fin 7 × Bool))
    (h : okJ acc x = false) : gJ (acc ++ x :: l) = 0 := by
  unfold gJ; split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨hlen, hinj⟩, hsh⟩, hred⟩, hblue⟩ := hc
    set L := acc ++ x :: l with hL
    have hmap : (acc ++ x :: l).map Prod.fst = acc.map Prod.fst ++ x.1 :: l.map Prod.fst := by simp
    have hok : okP (acc.map Prod.fst) x.1 = true := by
      apply okP_of (acc.map Prod.fst) (l.map Prod.fst) x.1
      · rw [← hmap]; simp only [L] at hlen; simpa using hlen
      · rw [← hmap, fL_map_fst]; exact hinj
      · rw [← hmap, fL_map_fst]; exact hsh
    have hj : acc.length < 7 := by simp [L] at hlen; omega
    simp only [okJ, hok, Bool.true_and, Bool.not_eq_false', List.any_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨i, hi, hlt, hrb⟩ := h
    have hfi : fJ L ⟨i, by omega⟩ = (acc.getD i (0, false)).1 := by
      simp only [fJ, L]; rw [getD_append_lt _ _ _ _ hi]
    have hci : cJ L ⟨i, by omega⟩ = (acc.getD i (0, false)).2 := by
      simp only [cJ, L]; rw [getD_append_lt _ _ _ _ hi]
    have hfj : fJ L ⟨acc.length, hj⟩ = x.1 := by simp only [fJ, L]; rw [getD_append_eq]
    have hcj : cJ L ⟨acc.length, hj⟩ = x.2 := by simp only [cJ, L]; rw [getD_append_eq]
    rcases hrb with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
    · have : redB (fJ L) (cJ L) = true := by
        rw [redB_iff]
        refine ⟨⟨i, by omega⟩, ⟨acc.length, hj⟩, Fin.mk_lt_mk.2 hi, ?_, ?_, ?_, ?_⟩
        · rw [hfi, hfj]; exact hlt
        · rw [hci]; exact h1
        · rw [hcj]; exact h2
        · rw [hfj, mem_band']; exact h3
      rw [this] at hred; exact absurd hred (by decide)
    · have : blueB (fJ L) (cJ L) = true := by
        rw [blueB_iff]
        refine ⟨⟨i, by omega⟩, ⟨acc.length, hj⟩, Fin.mk_lt_mk.2 hi, ?_, ?_, ?_, ?_⟩
        · rw [hfi, hfj]; exact hlt
        · rw [hci]; exact h1
        · rw [hcj]; exact h2
        · rw [hfi, mem_band']; exact h3
      rw [this] at hblue; exact absurd hblue (by decide)
  · rfl

theorem countB_band : countB band = pcount okJ gJ 7 [] := by
  classical
  rw [← sum_ofFn_eq_pcount okJ gJ gJ_H]
  unfold countB
  rw [card_perm_prod_filter (fun f c => InShape band f ∧ ¬ HasRedPair band f c ∧
    ¬ HasBluePair band f c), card_filter,
    ← (Equiv.arrowProdEquivProdArrow (Fin 7) (fun _ => Fin 7) (fun _ => Bool)).sum_comp]
  refine Finset.sum_congr rfl fun F _ => ?_
  have h1 : fJ (List.ofFn F) = fun i => (F i).1 := by funext i; simp only [fJ, getD_ofFn7]
  have h2 : cJ (List.ofFn F) = fun i => (F i).2 := by funext i; simp only [cJ, getD_ofFn7]
  simp only [gJ, h1, h2, List.length_ofFn, Equiv.arrowProdEquivProdArrow_apply,
    ← Finite.injective_iff_bijective, ← injB_iff, ← shapeB_iff, ← redB_iff, ← blueB_iff]
  generalize injB (fun c => (F c).1) = b1
  generalize shapeB (fun c => (F c).1) = b2
  generalize redB (fun c => (F c).1) (fun c => (F c).2) = b3
  generalize blueB (fun c => (F c).1) (fun c => (F c).2) = b4
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

end OpenProblemsLab.Sportiello
