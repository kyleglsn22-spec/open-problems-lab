import Lab.HenningYeoW.P2Fin
import Lab.HenningYeoW.P2Disp
import Lab.HenningYeoW.Pendant
import Lab.HenningYeoW.Claim4

/-!
# (P2): a leafless minimal counterexample has no pendant gadget with an inner leaf next to a
vertex `x` of degree 3 whose deletion leaves the gadget in a component

Labels: the gadget (class representative, via `iso_rep`) `0 … 9`, `x = 10`, and the third vertex
`w` of the edge `{x, z, w}` through the leaf `z = 7`: label `11` if it is not a gadget vertex,
otherwise its gadget label `j < 7`. The other two edges at `x` are known through their traces
on the gadget (`a₁, a₂ ∈ TN`). Each case is looked up in the tables (`tabN`, `tabG`) and closed
by `finishW`.
-/

namespace OpenProblemsLab.HYW

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

open Bit

lemma lt10_of_testBit {a k : ℕ} (ha : a < 1024) (hk : a.testBit k = true) : k < 10 := by
  by_contra hk'
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)))] at hk
  exact absurd hk (by simp)

lemma image_dec_eq {n : ℕ} (hn : 10 ≤ n) (φ : Fin n → α) (g : Fin 10 → α)
    (hφg : ∀ i : Fin 10, φ (Fin.castLE hn i) = g i) {a : ℕ} (ha : a < 1024) :
    (dec n a).image φ = (dec 10 a).image g := by
  ext u
  simp only [Finset.mem_image, mem_dec]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h10 := lt10_of_testBit ha hi
    exact ⟨⟨i, h10⟩, hi, by rw [← hφg]; rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨Fin.castLE hn i, hi, hφg i⟩

lemma trace_mem {n : ℕ} (hn : 11 ≤ n) (φ : Fin n → α) (g : Fin 10 → α)
    (hφg : ∀ i : Fin 10, φ (Fin.castLE (by omega) i) = g i) {x : α} (hφx : φ ⟨10, by omega⟩ = x)
    {oo : Finset α} (hrest : ∀ i : Fin n, 11 ≤ (i : ℕ) → φ i ∉ oo) (hxoo : x ∈ oo) (i : Fin n) :
    φ i ∈ oo ↔ i ∈ dec n (1024 ||| enc (Finset.univ.filter fun k : Fin 10 => g k ∈ oo)) := by
  rw [mem_dec_lor, mem_dec, mem_dec, show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_two_pow,
    decide_eq_true_iff, testBit_enc]
  rcases lt_trichotomy (i : ℕ) 10 with h | h | h
  · have hφi : φ i = g ⟨i, h⟩ := by rw [← hφg]; rfl
    rw [hφi]
    constructor
    · intro hm; exact Or.inr ⟨⟨i, h⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩
    · rintro (h' | ⟨k, hk, hki⟩)
      · omega
      · have : k = ⟨i, h⟩ := Fin.ext hki
        subst this; exact (Finset.mem_filter.1 hk).2
  · have hφi : φ i = x := by rw [← hφx]; congr 1; exact Fin.ext h
    rw [hφi]; simp [hxoo, h]
  · constructor
    · intro hm; exact absurd hm (hrest i (by omega))
    · rintro (h' | ⟨k, -, hki⟩)
      · omega
      · have := k.isLt; omega

/-- Linearity at `x`. -/
lemma lin_at {E : Finset (Finset α)} (hL : IsL3 E) {x : α} {A B : Finset α} (hA : A ∈ E)
    (hB : B ∈ E) (hAB : A ≠ B) (hxA : x ∈ A) (hxB : x ∈ B) {u : α} (huA : u ∈ A) (huB : u ∈ B) :
    u = x := by
  by_contra hux
  have hlin := hL.linear A hA B hB hAB
  have hsub : ({u, x} : Finset α) ⊆ A ∩ B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.2 ⟨huA, huB⟩
    · exact Finset.mem_inter.2 ⟨hxA, hxB⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hux] at this
  omega

/-- A trace of an `x`-edge is in `TN`. -/
lemma trace_TN {E : Finset (Finset α)} (hL : IsL3 E) (r : Fin 12) (g : Fin 10 → α)
    (hg : Function.Injective g) {x : α}
    (hFE : (gadget (repL r) (repA r) (repB r)).image (Finset.image g) ⊆ E)
    (hxF : ∀ e ∈ (gadget (repL r) (repA r) (repB r)).image (Finset.image g), x ∉ e)
    {oo : Finset α} (hoo : oo ∈ E) (hxoo : x ∈ oo) (h7 : g 7 ∉ oo) :
    enc (Finset.univ.filter fun k : Fin 10 => g k ∈ oo) ∈ TNv r := by
  set A := Finset.univ.filter fun k : Fin 10 => g k ∈ oo with hA
  rw [← TNv_eq r, List.mem_filter, List.mem_range]
  refine ⟨by simpa using enc_lt A, ?_⟩
  unfold condB
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  have hcardA : ∀ s : Finset (Fin 10), (s.image g).card = s.card := fun s =>
    Finset.card_image_of_injective _ hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_land, Nat.zero_testBit, show (128 : ℕ) = 2 ^ 7 by norm_num,
      Nat.testBit_two_pow]
    by_cases hk : 7 = k
    · subst hk
      cases hb : (enc A).testBit 7
      · rfl
      · obtain ⟨i, hi, hi7⟩ := (testBit_enc A 7).1 hb
        have : i = 7 := Fin.ext hi7
        subst this
        exact absurd (Finset.mem_filter.1 hi).2 h7
    · simp [hk]
  · rw [← card_dec, dec_enc]
    have hsub : A.image g ⊆ oo.erase x := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      refine Finset.mem_erase.2 ⟨fun h' => ?_, (Finset.mem_filter.1 hi).2⟩
      obtain ⟨e, he, hie⟩ := rep_cover r i
      exact hxF _ (Finset.mem_image_of_mem _ he) (h' ▸ Finset.mem_image_of_mem g hie)
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hxoo, hL.card3 oo hoo, hcardA] at this
    omega
  · intro e he
    rw [← card_dec]
    have hdec : dec 10 (enc A &&& e) = A ∩ dec 10 e := by
      ext i; rw [mem_dec_land, dec_enc, Finset.mem_inter]
    rw [hdec]
    have heF : (dec 10 e).image g ∈ (gadget (repL r) (repA r) (repB r)).image (Finset.image g) :=
      Finset.mem_image_of_mem _ (rep_decL r ▸ mem_decL.2 ⟨e, he, rfl⟩)
    have hne : oo ≠ (dec 10 e).image g := fun h' => hxF _ heF (h' ▸ hxoo)
    have hlin := hL.linear oo hoo _ (hFE heF) hne
    have hsub : (A ∩ dec 10 e).image g ⊆ oo ∩ (dec 10 e).image g := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨hiA, hie⟩ := Finset.mem_inter.1 hi
      exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hiA).2, Finset.mem_image_of_mem g hie⟩
    have := Finset.card_le_card hsub
    rw [hcardA] at this
    omega

lemma ext12_inj {g : Fin 10 → α} (hg : Function.Injective g) {x w : α} (hgx : ∀ i, g i ≠ x)
    (hgw : ∀ i, g i ≠ w) (hxw : x ≠ w) :
    Function.Injective (fun i : Fin 12 =>
      if hi : (i : ℕ) < 10 then g ⟨i, hi⟩ else if (i : ℕ) = 10 then x else w) := by
  intro i j hij
  simp only at hij
  apply Fin.ext
  by_cases hi : (i : ℕ) < 10 <;> by_cases hj : (j : ℕ) < 10 <;> simp only [hi, hj, dif_pos,
    dif_neg, not_false_eq_true] at hij
  · have := hg hij; simp only [Fin.mk.injEq] at this; exact this
  · split_ifs at hij
    · exact absurd hij (hgx _)
    · exact absurd hij (hgw _)
  · split_ifs at hij
    · exact absurd hij.symm (hgx _)
    · exact absurd hij.symm (hgw _)
  · have hi' := i.isLt; have hj' := j.isLt
    split_ifs at hij with h1 h2 h2
    · omega
    · exact absurd hij hxw
    · exact absurd hij.symm hxw
    · omega

lemma ext11_inj {g : Fin 10 → α} (hg : Function.Injective g) {x : α} (hgx : ∀ i, g i ≠ x) :
    Function.Injective (fun i : Fin 11 => if hi : (i : ℕ) < 10 then g ⟨i, hi⟩ else x) := by
  intro i j hij
  simp only at hij
  apply Fin.ext
  have hi' := i.isLt; have hj' := j.isLt
  by_cases hi : (i : ℕ) < 10 <;> by_cases hj : (j : ℕ) < 10 <;> simp only [hi, hj, dif_pos,
    dif_neg, not_false_eq_true] at hij
  · have := hg hij; simp only [Fin.mk.injEq] at this; exact this
  · exact absurd hij (hgx _)
  · exact absurd hij.symm (hgx _)
  · omega

lemma dec12_3200 : ∀ i : Fin 12, i ∈ dec 12 3200 ↔ (i : ℕ) = 7 ∨ (i : ℕ) = 10 ∨ (i : ℕ) = 11 := by
  decide

lemma dec11_s0 : ∀ j : Fin 7, ∀ i : Fin 11,
    i ∈ dec 11 (1152 + 2 ^ (j : ℕ)) ↔ (i : ℕ) = 7 ∨ (i : ℕ) = 10 ∨ (i : ℕ) = j := by
  decide

lemma dec12_2048 : ∀ i : Fin 12, i ∈ dec 12 2048 ↔ (i : ℕ) = 11 := by decide

lemma dec11_0 : ∀ i : Fin 11, i ∉ dec 11 0 := by decide

/-- **(P2) for a class representative.** -/
theorem p2_rep {E : Finset (Finset α)} (h : MinCex E) (hleaf : ∀ v, deg E v ≠ 1) {x : α}
    (hx : deg E x = 3) {K : Finset (Finset α)} (hK : IsClosed (del E {x}) K) (r : Fin 12)
    (g : Fin 10 → α) (hg : Function.Injective g)
    (hFK : (gadget (repL r) (repA r) (repB r)).image (Finset.image g) ⊆ K)
    (hpend : ∀ e ∈ K, e ∉ (gadget (repL r) (repA r) (repB r)).image (Finset.image g) →
      Disjoint e (verts ((gadget (repL r) (repA r) (repB r)).image (Finset.image g)) \
        (dec 10 (fmv r)).image g)) : False := by
  set G := gadget (repL r) (repA r) (repB r) with hG
  set F := G.image (Finset.image g) with hF
  obtain ⟨hnd, hlt⟩ := rep_nd r
  obtain ⟨hfm, h7f⟩ := rep_fm r
  obtain ⟨h789, h7only⟩ := rep_789 r
  have hdecL : decL 10 (Lmv r) = G := rep_decL r
  have hKE : K ⊆ E := hK.1.trans (del_subset _ _)
  have hFE : F ⊆ E := hFK.trans hKE
  have hxF : ∀ e ∈ F, x ∉ e := fun e he hxe =>
    Finset.disjoint_singleton_right.1 (mem_del.1 (hK.1 (hFK he))).2 hxe
  have hgV : ∀ i, g i ∈ verts F := fun i => by
    obtain ⟨e, he, hie⟩ := rep_cover r i
    exact subset_verts (Finset.mem_image_of_mem _ he) (Finset.mem_image_of_mem g hie)
  have hgx : ∀ i, g i ≠ x := fun i hi => by
    obtain ⟨e, he, hie⟩ := rep_cover r i
    exact hxF _ (Finset.mem_image_of_mem _ he) (hi ▸ Finset.mem_image_of_mem g hie)
  have hFmask : ∀ e ∈ F, ∃ a ∈ Lmv r, e = (dec 10 a).image g := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    rw [← hdecL] at he'
    obtain ⟨a, ha, rfl⟩ := mem_decL.1 he'
    exact ⟨a, ha, rfl⟩
  have hmaskF : ∀ a ∈ Lmv r, (dec 10 a).image g ∈ F := fun a ha =>
    Finset.mem_image_of_mem _ (hdecL ▸ mem_decL.2 ⟨a, ha, rfl⟩)
  -- the edge through the leaf
  set l7 := ({7, 8, 9} : Finset (Fin 10)).image g with hl7
  have hl7F : l7 ∈ F := Finset.mem_image_of_mem _ h789
  have h7l7 : g 7 ∈ l7 := Finset.mem_image_of_mem g (by simp)
  obtain ⟨e7, he7, he7l, h7e7⟩ : ∃ e7 ∈ E, e7 ≠ l7 ∧ g 7 ∈ e7 := by
    by_contra hno
    push Not at hno
    exact hleaf (g 7) ((deg_eq_one_iff (hFE hl7F) h7l7).2 fun f hf h7f' =>
      by_contra fun hne => hno f hf hne h7f')
  have hg7f : g 7 ∉ (dec 10 (fmv r)).image g := fun hm => h7f (hg.mem_finset_image.1 hm)
  have hxe7 : x ∈ e7 := by
    by_contra hxe7
    have he7d : e7 ∈ del E {x} := mem_del.2 ⟨he7, Finset.disjoint_singleton_right.2 hxe7⟩
    have he7K : e7 ∈ K :=
      hK.2 e7 he7d (Finset.not_disjoint_iff.2 ⟨g 7, h7e7, verts_mono hFK (hgV 7)⟩)
    have he7F : e7 ∉ F := by
      intro hm
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hm
      have : (7 : Fin 10) ∈ e := hg.mem_finset_image.1 h7e7
      exact he7l (by rw [h7only e he this])
    exact Finset.disjoint_left.1 (hpend e7 he7K he7F) h7e7 (Finset.mem_sdiff.2 ⟨hgV 7, hg7f⟩)
  -- the three edges at `x`
  set Ex := E.filter (x ∈ ·) with hEx
  have hEx3 : Ex.card = 3 := hx
  have he7Ex : e7 ∈ Ex := Finset.mem_filter.2 ⟨he7, hxe7⟩
  have h2 : (Ex.erase e7).card = 2 := by rw [Finset.card_erase_of_mem he7Ex, hEx3]
  obtain ⟨o1, o2, ho12, hEq⟩ := Finset.card_eq_two.1 h2
  have ho1 : o1 ∈ Ex.erase e7 := by rw [hEq]; simp
  have ho2 : o2 ∈ Ex.erase e7 := by rw [hEq]; simp
  obtain ⟨ho1e7, ho1Ex⟩ := Finset.mem_erase.1 ho1
  obtain ⟨ho2e7, ho2Ex⟩ := Finset.mem_erase.1 ho2
  obtain ⟨ho1E, hxo1⟩ := Finset.mem_filter.1 ho1Ex
  obtain ⟨ho2E, hxo2⟩ := Finset.mem_filter.1 ho2Ex
  have hxall : ∀ f ∈ E, x ∈ f → f = e7 ∨ f = o1 ∨ f = o2 := by
    intro f hf hxf
    by_cases hfe : f = e7
    · exact Or.inl hfe
    have : f ∈ Ex.erase e7 := Finset.mem_erase.2 ⟨hfe, Finset.mem_filter.2 ⟨hf, hxf⟩⟩
    rw [hEq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact Or.inr this
  obtain ⟨o, ho0, ho1', ho2'⟩ : ∃ o : Fin 3 → Finset α, o 0 = e7 ∧ o 1 = o1 ∧ o 2 = o2 :=
    ⟨![e7, o1, o2], rfl, rfl, rfl⟩
  have hj3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hoE : ∀ j, o j ∈ E := by
    intro j; rcases hj3 j with rfl | rfl | rfl <;> simp only [ho0, ho1', ho2'] <;> assumption
  have hxo : ∀ j, x ∈ o j := by
    intro j; rcases hj3 j with rfl | rfl | rfl <;> simp only [ho0, ho1', ho2'] <;> assumption
  have hoinj : Function.Injective o := by
    intro i j hij
    rcases hj3 i with rfl | rfl | rfl <;> rcases hj3 j with rfl | rfl | rfl <;>
      simp only [ho0, ho1', ho2'] at hij <;>
      first | rfl | exact absurd hij.symm ho1e7 | exact absurd hij.symm ho2e7 | exact absurd hij ho1e7 | exact absurd hij ho2e7 | exact absurd hij ho12 | exact absurd hij.symm ho12
  -- the vertex `w`
  have he7c := h.L.card3 e7 he7
  obtain ⟨w, hw⟩ : ((e7.erase x).erase (g 7)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hgx 7, h7e7⟩),
      Finset.card_erase_of_mem hxe7, he7c]
    norm_num
  have hwg7 : w ≠ g 7 := Finset.ne_of_mem_erase hw
  have hwx : w ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hwe7 : w ∈ e7 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have he7eq : e7 = {x, g 7, w} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [he7c, Finset.card_insert_of_notMem (by simp [(hgx 7).symm, hwx.symm]),
        Finset.card_pair hwg7.symm]
  have hwo1 : w ∉ o1 := fun h' => hwx (lin_at h.L he7 ho1E (Ne.symm ho1e7) hxe7 hxo1 hwe7 h')
  have hwo2 : w ∉ o2 := fun h' => hwx (lin_at h.L he7 ho2E (Ne.symm ho2e7) hxe7 hxo2 hwe7 h')
  have h7o1 : g 7 ∉ o1 := fun h' => hgx 7 (lin_at h.L he7 ho1E (Ne.symm ho1e7) hxe7 hxo1 h7e7 h')
  have h7o2 : g 7 ∉ o2 := fun h' => hgx 7 (lin_at h.L he7 ho2E (Ne.symm ho2e7) hxe7 hxo2 h7e7 h')
  -- traces
  have ha1 := trace_TN h.L r g hg hFE hxF ho1E hxo1 h7o1
  have ha2 := trace_TN h.L r g hg hFE hxF ho2E hxo2 h7o2
  set a1 := enc (Finset.univ.filter fun k : Fin 10 => g k ∈ o1) with ha1def
  set a2 := enc (Finset.univ.filter fun k : Fin 10 => g k ∈ o2) with ha2def
  -- unknown edges at a gadget vertex lie on the attaching line
  have hunk : ∀ f ∈ E, (∀ a ∈ Lmv r, f ≠ (dec 10 a).image g) → (∀ j, f ≠ o j) → ∀ k : Fin 10,
      g k ∈ f → k ∈ dec 10 (fmv r) := by
    intro f hf hfL hfo k hk
    have hxf : x ∉ f := fun hxf => by
      rcases hxall f hf hxf with rfl | rfl | rfl
      exacts [(hfo 0 ho0.symm).elim, (hfo 1 ho1'.symm).elim, (hfo 2 ho2'.symm).elim]
    have hfd : f ∈ del E {x} := mem_del.2 ⟨hf, Finset.disjoint_singleton_right.2 hxf⟩
    have hfK : f ∈ K := hK.2 f hfd (Finset.not_disjoint_iff.2 ⟨g k, hk, verts_mono hFK (hgV k)⟩)
    have hfF : f ∉ F := fun hm => by
      obtain ⟨a, ha, rfl⟩ := hFmask f hm
      exact hfL a ha rfl
    by_contra hkf
    exact Finset.disjoint_left.1 (hpend f hfK hfF) hk
      (Finset.mem_sdiff.2 ⟨hgV k, fun hm => hkf (hg.mem_finset_image.1 hm)⟩)
  by_cases hwg : ∃ j, g j = w
  · -- `w` is a gadget vertex: labels `Fin 11`
    obtain ⟨j0, rfl⟩ := hwg
    have hj7 : j0 ≠ 7 := fun h' => hwg7 (by rw [h'])
    have hj89 : (j0 : ℕ) < 7 := by
      by_contra hj
      have hj' : j0 = 8 ∨ j0 = 9 := by
        have := j0.isLt
        rcases (show (j0 : ℕ) = 7 ∨ (j0 : ℕ) = 8 ∨ (j0 : ℕ) = 9 by omega) with h' | h' | h'
        · exact absurd (Fin.ext h') hj7
        · exact Or.inl (Fin.ext h')
        · exact Or.inr (Fin.ext h')
      have hjl7 : g j0 ∈ l7 := Finset.mem_image_of_mem g (by rcases hj' with rfl | rfl <;> simp)
      have hlin := h.L.linear e7 he7 l7 (hFE hl7F) he7l
      have hsub : ({g 7, g j0} : Finset α) ⊆ e7 ∩ l7 := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact Finset.mem_inter.2 ⟨h7e7, h7l7⟩
        · exact Finset.mem_inter.2 ⟨hwe7, hjl7⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hwg7.symm] at this
      omega
    set j : Fin 7 := ⟨j0, hj89⟩ with hjdef
    set φ : Fin 11 → α := fun i => if hi : (i : ℕ) < 10 then g ⟨i, hi⟩ else x with hφ
    have hφinj : Function.Injective φ := ext11_inj hg hgx
    have hφg : ∀ i : Fin 10, φ (Fin.castLE (by norm_num) i) = g i := by
      intro i; simp only [hφ, Fin.val_castLE, i.isLt, dif_pos]
    have hφx : φ ⟨10, by norm_num⟩ = x := by simp [hφ]
    have hφlt : ∀ i : Fin 11, (i : ℕ) < 10 → ∃ k : Fin 10, φ i = g k ∧ (k : ℕ) = i :=
      fun i hi => ⟨⟨i, hi⟩, by simp [hφ, hi], rfl⟩
    have hφ10 : ∀ i : Fin 11, ¬ (i : ℕ) < 10 → φ i = x := fun i hi => by simp [hφ, hi]
    have himg : ∀ a ∈ Lmv r, (dec 11 a).image φ = (dec 10 a).image g := fun a ha =>
      image_dec_eq (by norm_num) φ g hφg (hlt a ha)
    obtain ⟨ent, hent⟩ := okAll_spec (tabG r j) ha1 ha2
    refine finishW h hleaf φ hφinj hnd (fun a ha => lt_of_lt_of_le (hlt a ha) (by norm_num)) hfm o
      ?_ hoE ?_ hoinj ?_ ?_ ?_ hent
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_decL.1 he
      rw [himg a ha]; exact hFE (hmaskF a ha)
    · intro jj e he hoe
      obtain ⟨a, ha, rfl⟩ := mem_decL.1 he
      rw [himg a ha] at hoe
      exact hxF _ (hmaskF a ha) (hoe ▸ hxo jj)
    · intro jj i
      rcases hj3 jj with rfl | rfl | rfl
      · rw [ho0]
        show φ i ∈ e7 ↔ i ∈ dec 11 (1152 + 2 ^ (j : ℕ))
        rw [dec11_s0 j i, he7eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hi : (i : ℕ) < 10
        · obtain ⟨k, hk, hki⟩ := hφlt i hi
          rw [hk]
          constructor
          · rintro (h' | h' | h')
            · exact absurd h' (hgx k)
            · left; rw [← hki, hg h']; rfl
            · right; right; rw [← hki, hg h']
          · rintro (h' | h' | h')
            · right; left; rw [show k = 7 from Fin.ext (by rw [hki, h']; rfl)]
            · omega
            · right; right; rw [show k = j0 from Fin.ext (by rw [hki, h'])]
        · rw [hφ10 i hi]
          have : (i : ℕ) = 10 := by have := i.isLt; omega
          simp [this]
      · rw [ho1']
        show φ i ∈ o1 ↔ i ∈ dec 11 (1024 ||| a1)
        exact trace_mem (by norm_num) φ g hφg hφx (fun i hi => absurd i.isLt (by omega)) hxo1 i
      · rw [ho2']
        show φ i ∈ o2 ↔ i ∈ dec 11 (1024 ||| a2)
        exact trace_mem (by norm_num) φ g hφg hφx (fun i hi => absurd i.isLt (by omega)) hxo2 i
    · intro f hf hfL hfo i hi
      have hfL' : ∀ a ∈ Lmv r, f ≠ (dec 10 a).image g := fun a ha hfa =>
        hfL _ (mem_decL.2 ⟨a, ha, rfl⟩) (by rw [himg a ha]; exact hfa)
      by_cases hi10 : (i : ℕ) < 10
      · obtain ⟨k, hk, hki⟩ := hφlt i hi10
        have := hunk f hf hfL' hfo k (hk ▸ hi)
        rw [mem_dec_lor]; left
        rw [mem_dec] at this ⊢; rw [← hki]; exact this
      · rw [hφ10 i hi10] at hi
        rcases hxall f hf hi with rfl | rfl | rfl
        exacts [(hfo 0 ho0.symm).elim, (hfo 1 ho1'.symm).elim, (hfo 2 ho2'.symm).elim]
    · intro i hi; exact absurd hi (dec11_0 i)
  · -- `w` is new: labels `Fin 12`
    push Not at hwg
    set φ : Fin 12 → α := fun i =>
      if hi : (i : ℕ) < 10 then g ⟨i, hi⟩ else if (i : ℕ) = 10 then x else w with hφ
    have hφinj : Function.Injective φ := ext12_inj hg hgx hwg hwx.symm
    have hφg : ∀ i : Fin 10, φ (Fin.castLE (by norm_num) i) = g i := by
      intro i; simp only [hφ, Fin.val_castLE, i.isLt, dif_pos]
    have hφx : φ ⟨10, by norm_num⟩ = x := by simp [hφ]
    have hφlt : ∀ i : Fin 12, (i : ℕ) < 10 → ∃ k : Fin 10, φ i = g k ∧ (k : ℕ) = i :=
      fun i hi => ⟨⟨i, hi⟩, by simp [hφ, hi], rfl⟩
    have hφ10 : ∀ i : Fin 12, (i : ℕ) = 10 → φ i = x := fun i hi => by simp [hφ, hi]
    have hφ11 : ∀ i : Fin 12, (i : ℕ) = 11 → φ i = w := fun i hi => by simp [hφ, hi]
    have himg : ∀ a ∈ Lmv r, (dec 12 a).image φ = (dec 10 a).image g := fun a ha =>
      image_dec_eq (by norm_num) φ g hφg (hlt a ha)
    have hrest : ∀ oo : Finset α, w ∉ oo → ∀ i : Fin 12, 11 ≤ (i : ℕ) → φ i ∉ oo := by
      intro oo hwoo i hi
      rw [hφ11 i (by have := i.isLt; omega)]; exact hwoo
    obtain ⟨ent, hent⟩ := okAll_spec (tabN r) ha1 ha2
    refine finishW h hleaf φ hφinj hnd (fun a ha => lt_of_lt_of_le (hlt a ha) (by norm_num)) hfm o
      ?_ hoE ?_ hoinj ?_ ?_ ?_ hent
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_decL.1 he
      rw [himg a ha]; exact hFE (hmaskF a ha)
    · intro jj e he hoe
      obtain ⟨a, ha, rfl⟩ := mem_decL.1 he
      rw [himg a ha] at hoe
      exact hxF _ (hmaskF a ha) (hoe ▸ hxo jj)
    · intro jj i
      rcases hj3 jj with rfl | rfl | rfl
      · rw [ho0]
        show φ i ∈ e7 ↔ i ∈ dec 12 3200
        rw [dec12_3200 i, he7eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hi : (i : ℕ) < 10
        · obtain ⟨k, hk, hki⟩ := hφlt i hi
          rw [hk]
          constructor
          · rintro (h' | h' | h')
            · exact absurd h' (hgx k)
            · left; rw [← hki, hg h']; rfl
            · exact absurd h' (hwg k)
          · rintro (h' | h' | h')
            · right; left; rw [show k = 7 from Fin.ext (by rw [hki, h']; rfl)]
            · omega
            · omega
        · by_cases hi10 : (i : ℕ) = 10
          · rw [hφ10 i hi10]; simp [hi10]
          · have hi11 : (i : ℕ) = 11 := by have := i.isLt; omega
            rw [hφ11 i hi11]; simp [hi11]
      · rw [ho1']
        show φ i ∈ o1 ↔ i ∈ dec 12 (1024 ||| a1)
        exact trace_mem (by norm_num) φ g hφg hφx (hrest o1 hwo1) hxo1 i
      · rw [ho2']
        show φ i ∈ o2 ↔ i ∈ dec 12 (1024 ||| a2)
        exact trace_mem (by norm_num) φ g hφg hφx (hrest o2 hwo2) hxo2 i
    · intro f hf hfL hfo i hi
      have hfL' : ∀ a ∈ Lmv r, f ≠ (dec 10 a).image g := fun a ha hfa =>
        hfL _ (mem_decL.2 ⟨a, ha, rfl⟩) (by rw [himg a ha]; exact hfa)
      rw [mem_dec_lor]
      by_cases hi10 : (i : ℕ) < 10
      · obtain ⟨k, hk, hki⟩ := hφlt i hi10
        have := hunk f hf hfL' hfo k (hk ▸ hi)
        left
        rw [mem_dec] at this ⊢; rw [← hki]; exact this
      · by_cases hix : (i : ℕ) = 10
        · rw [hφ10 i hix] at hi
          rcases hxall f hf hi with rfl | rfl | rfl
          exacts [(hfo 0 ho0.symm).elim, (hfo 1 ho1'.symm).elim, (hfo 2 ho2'.symm).elim]
        · right
          have hi11 : (i : ℕ) = 11 := by have := i.isLt; omega
          exact (dec12_2048 i).2 hi11
    · intro i hi
      have hi11 := (dec12_2048 i).1 hi
      rw [hφ11 i hi11]
      obtain ⟨f, hf, hfe7, hwf⟩ : ∃ f ∈ E, f ≠ e7 ∧ w ∈ f := by
        by_contra hno
        push Not at hno
        exact hleaf w ((deg_eq_one_iff he7 hwe7).2 fun f hf hwf => by_contra fun hne => hno f hf hne hwf)
      refine ⟨f, hf, ?_, ?_, hwf⟩
      · intro e he hfe
        obtain ⟨a, ha, rfl⟩ := mem_decL.1 he
        rw [himg a ha] at hfe
        rw [hfe] at hwf
        obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hwf
        exact hwg k hk
      · intro jj hfj
        rcases hj3 jj with rfl | rfl | rfl
        · exact hfe7 (hfj.trans ho0)
        · exact hwo1 ((hfj.trans ho1') ▸ hwf)
        · exact hwo2 ((hfj.trans ho2') ▸ hwf)

/-- **(P2).** -/
theorem p2_main {E : Finset (Finset α)} (h : MinCex E) (hleaf : ∀ v, deg E v ≠ 1) {x : α}
    (hx : deg E x = 3) {K : Finset (Finset α)} (hK : IsClosed (del E {x}) K)
    {F : Finset (Finset α)} {f : Finset α} (hP : IsPendant K F f) {z : α} (hz : deg K z = 1)
    (hzF : z ∈ verts F) (hzf : z ∉ f) : False := by
  obtain ⟨hFK, ⟨l, a, b, ha, hb, hab, g, hg, rfl⟩, hfF, hout⟩ := hP
  have hv : GValid l a b := ⟨ha, hb, hab⟩
  obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hfF
  obtain ⟨i, rfl⟩ := mem_verts_copy hzF
  have hzF1 : deg ((gadget l a b).image (fun e => e.image g)) (g i) = 1 := by
    have hle : deg ((gadget l a b).image (fun e => e.image g)) (g i) ≤ deg K (g i) :=
      Finset.card_le_card (Finset.filter_subset_filter _ hFK)
    have hpos : 0 < deg ((gadget l a b).image (fun e => e.image g)) (g i) := by
      rw [deg_copy hg]; exact gadget_cover l a b hv i
    omega
  have hi7 : i = 7 := gadget_leaf_unique l a b hv i (by rw [← deg_copy hg]; exact hzF1)
  subst hi7
  have h7f : (7 : Fin 10) ∉ f0 := fun h' => hzf ((image_mem_image_iff hg).2 h')
  obtain ⟨r, τ, hτ, hGτ, hfτ⟩ := iso_rep hv hf0 h7f
  have hFeq : (gadget l a b).image (fun e => e.image g) =
      (gadget (repL r) (repA r) (repB r)).image (Finset.image (g ∘ τ)) := by
    rw [← hGτ, Finset.image_image]
    congr 1
    ext e
    simp [Finset.image_image]
  have hfeq : f0.image g = (dec 10 (fmv r)).image (g ∘ τ) := by
    rw [← hfτ, Finset.image_image]
  refine p2_rep h hleaf hx hK r (g ∘ τ) (hg.comp hτ) (hFeq ▸ hFK) ?_
  rw [← hFeq, ← hfeq]
  exact hout

end OpenProblemsLab.HYW
