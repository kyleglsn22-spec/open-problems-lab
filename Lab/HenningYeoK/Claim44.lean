import Lab.HenningYeoK.Claim43

/-!
# Henning–Yeo Claim 4.4

For every 3-set `S₀ ⊆ S`, the hypergraph `H₃ = (H - {v₁, v₂}) + S₀` is linear but contains a copy
of `F₇` (this combines Claim 4.4 with the paragraph after it).
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

lemma hE_insert_le (f : Finset α) (F : Finset (Finset α)) : hE (insert f F) ≤ hE F + 1 := by
  have hsub : isoEdges (insert f F) ⊆ insert f (isoEdges F) := by
    intro g hg
    by_cases hgf : g = f
    · rw [hgf]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨?_, fun g' hg' hne => ?_⟩)
    · exact (Finset.mem_insert.1 (isoEdges_subset _ hg)).resolve_left hgf
    · exact (Finset.mem_filter.1 hg).2 g' (Finset.mem_insert_of_mem hg') hne
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

lemma IsL3.insert {F : Finset (Finset α)} (hL : IsL3 F) {f : Finset α} (hf : f.card = 3)
    (hlin : ∀ g ∈ F, (g ∩ f).card ≤ 1) : IsL3 (insert f F) := by
  constructor
  · intro g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact hf
    · exact hL.card3 g hg
  · intro a ha b hb hab
    rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · subst ha'; rw [Finset.inter_comm]; exact hlin b hb'
    · subst hb'; exact hlin a ha'
    · exact hL.linear a ha' b hb' hab

/-- Pairwise disjoint sets all meeting `S` number at most `|S|`. -/
lemma card_le_of_disjoint_meet {I : Finset (Finset α)}
    (hI : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint a b) (S : Finset α)
    (hS : ∀ a ∈ I, (a ∩ S).Nonempty) : I.card ≤ S.card := by
  rcases isEmpty_or_nonempty α with hα | hα
  · rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · obtain ⟨u, -⟩ := hS a ha; exact (IsEmpty.false u).elim
  choose! f hf using hS
  refine Finset.card_le_card_of_injOn f (fun a ha => (Finset.mem_inter.1 (hf a ha)).2) ?_
  intro a ha b hb hab
  by_contra hne
  have h1 := (Finset.mem_inter.1 (hf a ha)).1
  have h2 := (Finset.mem_inter.1 (hf b hb)).1
  rw [hab] at h1
  exact Finset.disjoint_left.1 (hI a ha b hb hne) h1 h2

/-- Isolated edges of `F - X` avoiding a set `C` of "covered" vertices number at most
`|N(X) \ C|`. -/
lemma hE_del_le {F : Finset (Finset α)} (h0 : hE F = 0) (X C : Finset α)
    (hC : ∀ u ∈ C, ∀ e ∈ isoEdges (del F X), u ∉ e) : hE (del F X) ≤ (nbr F X \ C).card := by
  refine card_le_of_disjoint_meet (fun a ha b hb hab => isoEdges_pairwise ha hb hab) _ ?_
  intro f hf
  obtain ⟨u, huf, hun⟩ := Finset.not_disjoint_iff.1 (iso_del_meets_nbr h0 hf)
  exact ⟨u, Finset.mem_inter.2 ⟨huf, Finset.mem_sdiff.2 ⟨hun, fun huC => hC u huC f hf huf⟩⟩⟩

/-- Counting neighbours of `s` not covered by `C`, when the edges in `B` have their other vertices
in `C`. -/
lemma card_nbr_sdiff_le {F : Finset (Finset α)} (h3 : ∀ e ∈ F, e.card = 3) (s : α)
    {B : Finset (Finset α)} (hB : B ⊆ hit F {s}) (C : Finset α)
    (hBC : ∀ f ∈ B, ∀ u ∈ f, u ≠ s → u ∈ C) :
    (nbr F {s} \ C).card + 2 * B.card ≤ 2 * deg F s := by
  have hsub : nbr F {s} \ C ⊆ (hit F {s} \ B).biUnion (fun f => f.erase s) := by
    intro w hw
    rw [Finset.mem_sdiff, nbr, Finset.mem_sdiff, Finset.mem_singleton] at hw
    obtain ⟨⟨hw1, hws⟩, hwC⟩ := hw
    obtain ⟨f, hf, hwf⟩ := mem_verts.1 hw1
    exact Finset.mem_biUnion.2 ⟨f, Finset.mem_sdiff.2 ⟨hf, fun hfB => hwC (hBC f hfB w hwf hws)⟩,
      Finset.mem_erase.2 ⟨hws, hwf⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ f ∈ hit F {s} \ B, (f.erase s).card = ∑ _f ∈ hit F {s} \ B, 2 := by
    refine Finset.sum_congr rfl fun f hf => ?_
    have hf' := (Finset.mem_sdiff.1 hf).1
    rw [mem_hit, Finset.disjoint_singleton_right, not_not] at hf'
    rw [Finset.card_erase_of_mem hf'.2, h3 f hf'.1]
  rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hB,
    card_hit_singleton] at h1
  have := Finset.card_le_card hB
  rw [card_hit_singleton] at this
  have : B.card * 2 ≤ deg F s * 2 := by omega
  rw [Nat.sub_mul] at h1
  omega

namespace Leaf

variable {E : Finset (Finset α)} {x v₁ v₂ : α} {e₁ e₂ : Finset α}

lemma verts_del12_sub (L : Leaf E x v₁ v₂ e₁ e₂) {w : α} (hw : w ∈ verts (del E {v₁, v₂})) :
    w ∈ verts E ∧ w ≠ x ∧ w ≠ v₁ ∧ w ≠ v₂ :=
  ⟨verts_mono (del_subset _ _) hw, fun h' => L.x_not_verts_del12 (h' ▸ hw),
    fun h' => not_verts_del12 (Or.inl h') hw, fun h' => not_verts_del12 (Or.inr h') hw⟩

lemma S_sub (L : Leaf E x v₁ v₂ e₁ e₂) {w : α} (hw : w ∈ (e₁ ∪ e₂) \ {v₁, v₂}) :
    w ∈ verts E ∧ w ≠ x ∧ w ≠ v₁ ∧ w ≠ v₂ := by
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    not_or] at hw
  refine ⟨?_, ?_, hw.2.1, hw.2.2⟩
  · rcases hw.1 with h' | h'
    · exact subset_verts L.e1E h'
    · exact subset_verts L.e2E h'
  · rintro rfl
    rcases hw.1 with h' | h'
    · exact L.x_not_e1 h'
    · exact L.x_not_e2 h'

/-- `n(H₃) ≤ n - 3` for `H₃ = (H - {v₁, v₂}) + S₀`, `S₀ ⊆ S`. -/
lemma card_verts_H3 (L : Leaf E x v₁ v₂ e₁ e₂) {S₀ : Finset α}
    (hS0 : S₀ ⊆ (e₁ ∪ e₂) \ {v₁, v₂}) :
    (verts (insert S₀ (del E {v₁, v₂}))).card + 3 ≤ (verts E).card := by
  have hsub : verts (insert S₀ (del E {v₁, v₂})) ⊆ verts E \ {x, v₁, v₂} := by
    intro w hw
    rw [verts_insert, Finset.mem_union] at hw
    have : w ∈ verts E ∧ w ≠ x ∧ w ≠ v₁ ∧ w ≠ v₂ := by
      rcases hw with hw | hw
      · exact L.S_sub (hS0 hw)
      · exact L.verts_del12_sub hw
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact this
  have h1 := Finset.card_le_card hsub
  have h2 : ({x, v₁, v₂} : Finset α) ⊆ verts E := subset_verts L.he
  have h3 : ({x, v₁, v₂} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨x, v₁, v₂, L.x1, L.x2, L.v12, rfl⟩
  rw [Finset.card_sdiff_of_subset h2, h3] at h1
  have := Finset.card_le_card h2
  rw [h3] at this
  omega


lemma H3_L3 (L : Leaf E x v₁ v₂ e₁ e₂) (h : MinCex E) {S₀ : Finset α}
    (hS0 : S₀ ⊆ (e₁ ∪ e₂) \ {v₁, v₂}) (hc : S₀.card = 3) : IsL3 (insert S₀ (del E {v₁, v₂})) :=
  (h.L.mono (del_subset _ _)).insert hc fun g hg =>
    (Finset.card_le_card fun w hw => Finset.mem_inter.2
      ⟨(Finset.mem_inter.1 hw).1, hS0 (Finset.mem_inter.1 hw).2⟩).trans (L.claim43 h hg)

/-- **(K-closure, Claim 4)**: `H₃` is in class `K`. A 3-regular `Q ⊆ H₃` must contain `S₀`
(else `Q ⊆ E`); then deleting `s ∈ S₀` from `H - {v₁, v₂}` is a strict reduction: the two other
`Q`-edges at `s` keep their vertices off isolated edges, so `h ≤ 2(c - 2)` and the drop is
`4A + (c + 3)B - h·C ≥ 35986 ≥ 2·17000 + 1021`. -/
lemma H3_K (L : Leaf E x v₁ v₂ e₁ e₂) (h : MinCex E) {S₀ : Finset α}
    (hS0 : S₀ ⊆ (e₁ ∪ e₂) \ {v₁, v₂}) (hc : S₀.card = 3) : No3Reg (insert S₀ (del E {v₁, v₂})) := by
  intro Q hQ hne
  by_contra hreg
  push Not at hreg
  have hL3 := L.H3_L3 h hS0 hc
  have hS0Q : S₀ ∈ Q := by
    by_contra hS
    obtain ⟨v, hv, hdv⟩ := h.K Q (fun f hf => del_subset _ _
      ((Finset.mem_insert.1 (hQ hf)).resolve_left fun h' => hS (h' ▸ hf))) hne
    exact hdv (hreg v hv)
  obtain ⟨s, hs⟩ : S₀.Nonempty := by rw [← Finset.card_pos, hc]; norm_num
  have hsQ : deg Q s = 3 := hreg s (subset_verts hS0Q hs)
  obtain ⟨hsV, hsx, hs1, hs2⟩ := L.S_sub (hS0 hs)
  have hS0Hs : S₀ ∉ (del E {v₁, v₂}) := fun h' => by
    have := L.claim43 h h'
    rw [Finset.inter_eq_left.2 hS0, hc] at this; omega
  -- the two other `Q`-edges at `s`
  set B := (Q.filter (s ∈ ·)).erase S₀ with hB
  have hBc : B.card = 2 := by
    rw [hB, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hS0Q, hs⟩)]
    have : (Q.filter (s ∈ ·)).card = 3 := hsQ
    omega
  have hBHs : ∀ f ∈ B, f ∈ (del E {v₁, v₂}) ∧ s ∈ f := fun f hf => by
    obtain ⟨hfS, hf'⟩ := Finset.mem_erase.1 hf
    obtain ⟨hfQ, hsf⟩ := Finset.mem_filter.1 hf'
    exact ⟨(Finset.mem_insert.1 (hQ hfQ)).resolve_left hfS, hsf⟩
  have hBhit : B ⊆ hit (del E {v₁, v₂}) {s} := fun f hf =>
    mem_hit.2 ⟨(hBHs f hf).1, Finset.not_disjoint_iff.2 ⟨s, (hBHs f hf).2, Finset.mem_singleton_self _⟩⟩
  -- degree of `s` in `(del E {v₁, v₂})`
  have hdHs : 2 ≤ deg (del E {v₁, v₂}) s := by
    have := Finset.card_le_card hBhit
    rw [card_hit_singleton, hBc] at this; exact this
  -- vertices of `B`-edges are not on isolated edges of `(del (del E {v₁, v₂}) {s})`
  set C := (verts B).erase s with hC
  have hCiso : ∀ u ∈ C, ∀ g ∈ isoEdges (del (del E {v₁, v₂}) {s}), u ∉ g := by
    intro u hu g hg hug
    obtain ⟨hus, huB⟩ := Finset.mem_erase.1 hu
    obtain ⟨f, hfB, huf⟩ := mem_verts.1 huB
    have hfQ : f ∈ Q := (Finset.mem_filter.1 (Finset.mem_erase.1 hfB).2).1
    have hsf := (hBHs f hfB).2
    have huQ : deg Q u = 3 := hreg u (subset_verts hfQ huf)
    have h2 : ((Q.filter (u ∈ ·)).erase f).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hfQ, huf⟩)]
      have : (Q.filter (u ∈ ·)).card = 3 := huQ
      omega
    obtain ⟨a, b, hab, habeq⟩ := Finset.card_eq_two.1 h2
    have key : ∀ k ∈ (Q.filter (u ∈ ·)).erase f, k ∈ (del (del E {v₁, v₂}) {s}) ∧ u ∈ k := by
      intro k hk
      obtain ⟨hkf, hk'⟩ := Finset.mem_erase.1 hk
      obtain ⟨hkQ, huk⟩ := Finset.mem_filter.1 hk'
      have hsk : s ∉ k := fun hsk => hkf (hL3.eq_of_two (hQ hkQ) (hQ hfQ) hus huk hsk huf hsf)
      have hkS : k ≠ S₀ := fun h' => hsk (h' ▸ hs)
      exact ⟨mem_del.2 ⟨(Finset.mem_insert.1 (hQ hkQ)).resolve_left hkS,
        Finset.disjoint_singleton_right.2 hsk⟩, huk⟩
    have ha := key a (by rw [habeq]; simp)
    have hb := key b (by rw [habeq]; simp)
    have hiso := (Finset.mem_filter.1 hg).2
    by_cases hag : a = g
    · have hbg : b ≠ g := fun h' => hab (hag.trans h'.symm)
      exact Finset.disjoint_left.1 (hiso b hb.1 hbg) hug hb.2
    · exact Finset.disjoint_left.1 (hiso a ha.1 hag) hug ha.2
  have hh := hE_del_le (L.claim42 h) {s} C hCiso
  have hcn := card_nbr_sdiff_le (fun e he => h.L.card3 e (del_subset _ _ he)) s hBhit C
    (fun f hf u huf hus => Finset.mem_erase.2 ⟨hus, mem_verts.2 ⟨f, hf, huf⟩⟩)
  rw [hBc] at hcn
  -- counts
  have hm1 : (del E {v₁, v₂}).card + 3 = E.card := L.card_del12 h.L
  have hm2 : (del (del E {v₁, v₂}) {s}).card + deg (del E {v₁, v₂}) s = (del E {v₁, v₂}).card := by
    rw [← card_hit_singleton]; exact card_del_add_hit (del E {v₁, v₂}) {s}
  have hn : (verts (del (del E {v₁, v₂}) {s})).card + 4 ≤ (verts E).card := by
    have hsub : verts (del (del E {v₁, v₂}) {s}) ⊆ verts E \ {x, v₁, v₂, s} := by
      intro w hw
      have hws : w ≠ s := fun h' =>
        Finset.disjoint_left.1 (verts_del_disjoint (del E {v₁, v₂}) {s}) hw (h' ▸ Finset.mem_singleton_self _)
      obtain ⟨h1, h2, h3, h4⟩ := L.verts_del12_sub (verts_mono (del_subset _ _) hw)
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h1, h2, h3, h4, hws⟩
    have h4 : ({x, v₁, v₂, s} : Finset α) ⊆ verts E := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [L.x_verts, L.v1_verts, L.v2_verts, hsV]
    have h4c : ({x, v₁, v₂, s} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hs2)]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨L.v12, Ne.symm hs1⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨L.x1, L.x2, Ne.symm hsx⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset h4, h4c] at this
    have := Finset.card_le_card h4
    rw [h4c] at this
    omega
  -- the reduction
  have hss : (del (del E {v₁, v₂}) {s}) ⊆ E := (del_subset _ _).trans (del_subset _ _)
  obtain ⟨T, hT, hTw⟩ := (h.ih (del (del E {v₁, v₂}) {s}) (by unfold sz; omega) (h.L.mono hss) (h.F7.mono hss)
    (h.K.mono hss)).1
  have hTs : IsTransversal (del E {v₁, v₂}) (insert s T) := by
    intro f hf
    by_cases hsf : s ∈ f
    · exact ⟨s, Finset.mem_inter.2 ⟨hsf, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨w, hw⟩ := hT f (mem_del.2 ⟨hf, Finset.disjoint_singleton_right.2 hsf⟩)
      exact ⟨w, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hw).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.1 hw).2⟩⟩
  obtain ⟨v, hv⟩ := L.cover hTs (Finset.mem_insert_self _ _) (Finset.mem_sdiff.1 (hS0 hs)).1
  have hc1 := Finset.card_insert_le v (insert s T)
  have hc2 := Finset.card_insert_le s T
  have h0 := h.hE_eq_zero
  refine h.no_strict hv ?_
  unfold wt at hTw ⊢
  rw [h0]
  omega

/-- **Claim 4.4** (with the paragraph after it): `H₃ = (H - {v₁, v₂}) + S₀` contains `F₇`. -/
lemma claim44 (L : Leaf E x v₁ v₂ e₁ e₂) (h : MinCex E) {S₀ : Finset α}
    (hS0 : S₀ ⊆ (e₁ ∪ e₂) \ {v₁, v₂}) (hc : S₀.card = 3) :
    ¬ F7Free (insert S₀ (del E {v₁, v₂})) := by
  intro hF
  set Hs := del E {v₁, v₂}
  have hm : Hs.card + 3 = E.card := L.card_del12 h.L
  have hn : (verts (insert S₀ Hs)).card + 3 ≤ (verts E).card := L.card_verts_H3 hS0
  have hm3 : (insert S₀ Hs).card ≤ Hs.card + 1 := Finset.card_insert_le _ _
  have hh3 : hE (insert S₀ Hs) ≤ 1 := by
    have := hE_insert_le S₀ Hs; rw [L.claim42 h] at this; exact this
  refine h.no_plus_one (E' := insert S₀ Hs) ?_ (L.H3_L3 h hS0 hc) hF (L.H3_K h hS0 hc) ?_ ?_
  · unfold sz; omega
  · intro T hT
    obtain ⟨s, hs⟩ := hT S₀ (Finset.mem_insert_self _ _)
    rw [Finset.mem_inter] at hs
    have hse : s ∈ e₁ ∪ e₂ := (Finset.mem_sdiff.1 (hS0 hs.1)).1
    obtain ⟨v, hv⟩ := L.cover (fun f hf => hT f (Finset.mem_insert_of_mem hf)) hs.2 hse
    exact ⟨insert v T, Finset.card_insert_le _ _, hv⟩
  · rw [Leaf.wt_eq h]; unfold wt; omega

end Leaf

end OpenProblemsLab.HYK
