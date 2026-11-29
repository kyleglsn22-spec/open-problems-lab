import Lab.HenningYeoK.PendT4

/-!
# (P0): a minimal counterexample has no pendant `H₁₀`/`H₁₀'`

A pendant gadget (`IsPendant`, `Framework.lean`) is a copy `F` of `H₁₀`/`H₁₀'` inside `E`, attached
through one of its edges `f`: no edge of `E` outside `F` meets the seven *inner* vertices
`verts F \ f`. If the leaf of the copy is inner, it is an exceptional vertex (`HasExc`), so a
minimal counterexample would have to fail `Good`; but deleting the seven inner vertices and
taking three inner vertices that cover `F \ {f}` is a good reduction:
`7A + 6B − C = 28063 + 23940 − 983 = 51020 ≥ 3 · 17000` (at most one isolated edge, `f`,
is created).
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

lemma pend_cover : ∀ l a b, GValid l a b → ∀ f0 ∈ gadget l a b, (7 : Fin 10) ∉ f0 →
    ∃ X0 ∈ (Finset.univ \ f0).powersetCard 3, ∀ e0 ∈ gadget l a b, e0 ≠ f0 →
      (e0 ∩ X0).Nonempty := by
  intro l
  fin_cases l
  · exact pend_cover_0
  · exact pend_cover_1
  · exact pend_cover_2
  · exact pend_cover_3
  · exact pend_cover_4

lemma gadget_card7 : ∀ l a b, GValid l a b → (gadget l a b).card = 7 := by
  intro l
  fin_cases l
  · exact gadget_card7_0
  · exact gadget_card7_1
  · exact gadget_card7_2
  · exact gadget_card7_3
  · exact gadget_card7_4

namespace MinCex

variable {E : Finset (Finset α)}

/-- **(P0)** A minimal counterexample has no pendant gadget whose leaf is inner. -/
theorem no_pendant (h : MinCex E) {F : Finset (Finset α)} {f : Finset α} (hP : IsPendant E F f)
    {z : α} (hzF : z ∈ verts F) (hzf : z ∉ f) (hz : deg F z = 1) : False := by
  have hP' := hP
  obtain ⟨hFE, ⟨l, a, b, ha, hb, hab, g, hg, rfl⟩, hfF, hout⟩ := hP
  have hv : GValid l a b := ⟨ha, hb, hab⟩
  obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.1 hfF
  obtain ⟨i, rfl⟩ := mem_verts_copy hzF
  have hi7 : i = 7 := gadget_leaf_unique l a b hv i (by rw [← deg_copy hg]; exact hz)
  subst hi7
  have h7f : (7 : Fin 10) ∉ f0 := fun h' => hzf ((image_mem_image_iff hg).2 h')
  obtain ⟨X0, hX0, hcov⟩ := pend_cover l a b hv f0 hf0 h7f
  obtain ⟨hX0s, hX0c⟩ := Finset.mem_powersetCard.1 hX0
  set F := (gadget l a b).image (fun e => e.image g) with hFdef
  set fE := f0.image g with hfE
  set I := verts F \ fE with hI
  set X := X0.image g with hX
  -- every vertex of the template is a vertex of the copy
  have hvF : ∀ j, g j ∈ verts F := fun j =>
    mem_verts_of_deg_pos (by rw [deg_copy hg]; exact gadget_cover l a b hv j)
  have hvFeq : verts F = Finset.univ.image g := by
    ext u; constructor
    · intro hu; obtain ⟨j, rfl⟩ := mem_verts_copy hu; simp
    · intro hu; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu; exact hvF j
  have hFV : verts F ⊆ verts E := verts_mono hFE
  have hcardF : (verts F).card = 10 := by
    rw [hvFeq, Finset.card_image_of_injective _ hg]; simp
  have hfEc : fE.card = 3 := h.L.card3 _ (hFE hfF)
  have hfEs : fE ⊆ verts F := subset_verts hfF
  have hIc : I.card = 7 := by
    rw [hI, Finset.card_sdiff_of_subset hfEs, hcardF, hfEc]
  -- edges meeting the inner vertices are edges of the copy
  have hinF : ∀ e ∈ E, ¬ Disjoint e I → e ∈ F := fun e he hd => by
    by_contra heF; exact hd (hout e he heF)
  -- the leaf has degree 1 in `E`
  have hzI : g 7 ∈ I := Finset.mem_sdiff.2 ⟨hzF, hzf⟩
  have hzE : deg E (g 7) = 1 := by
    rw [← hz]; unfold deg; congr 1; ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hze⟩
      exact ⟨hinF e he (Finset.not_disjoint_iff.2 ⟨g 7, hze, hzI⟩), hze⟩
    · rintro ⟨he, hze⟩; exact ⟨hFE he, hze⟩
  have hexc : HasExc E := ⟨g 7, hzE, Or.inr (Or.inr ⟨F, fE, hP', hzF, hzf⟩)⟩
  -- every edge of the copy other than `fE` meets `I`
  have hmeet : ∀ e ∈ F, e ≠ fE → ¬ Disjoint e I := by
    intro e he hef hd
    have hsub : e ⊆ fE := by
      intro u hu
      by_contra hu'
      exact Finset.disjoint_left.1 hd hu (Finset.mem_sdiff.2 ⟨subset_verts he hu, hu'⟩)
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hfEc, h.L.card3 e (hFE he)])
    exact hef this
  have hfdel : fE ∈ del E I := mem_del.2 ⟨hFE hfF, by
    rw [Finset.disjoint_left]; intro u hu hu'; exact (Finset.mem_sdiff.1 hu').2 hu⟩
  -- counts
  have hn : (verts (del E I)).card + 7 ≤ (verts E).card := by
    have hd := verts_del_disjoint E I
    have hsub : verts (del E I) ∪ I ⊆ verts E :=
      Finset.union_subset (verts_mono (del_subset E I)) (Finset.sdiff_subset.trans hFV)
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd, hIc] at this
    exact this
  have hFc : F.card = 7 := by
    rw [hFdef, Finset.card_image_of_injective _ (Finset.image_injective hg), gadget_card7 l a b hv]
  have hm : (del E I).card + 6 ≤ E.card := by
    have hsub : del E I ∪ F.erase fE ⊆ E :=
      Finset.union_subset (del_subset E I) ((Finset.erase_subset _ _).trans hFE)
    have hdisj : Disjoint (del E I) (F.erase fE) := by
      rw [Finset.disjoint_left]
      intro e he he'
      obtain ⟨hne, heF⟩ := Finset.mem_erase.1 he'
      exact hmeet e heF hne (mem_del.1 he).2
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hfF, hFc] at this
    omega
  have hh : hE (del E I) ≤ 1 := by
    unfold hE
    refine (Finset.card_le_card (t := {fE}) ?_).trans (by simp)
    intro e he
    rw [Finset.mem_singleton]
    by_contra hef
    obtain ⟨heD, hiso⟩ := Finset.mem_filter.1 he
    have heE := del_subset E I heD
    -- `e` meets another edge of `E`, since `E` has no isolated edge
    have h0 := h.hE_eq_zero
    have hnotiso : e ∉ isoEdges E := by
      intro hm'; rw [hE, Finset.card_eq_zero] at h0; rw [h0] at hm'; exact Finset.notMem_empty e hm'
    have : ∃ e' ∈ E, e' ≠ e ∧ ¬ Disjoint e e' := by
      by_contra hno; push Not at hno
      exact hnotiso (Finset.mem_filter.2 ⟨heE, fun e' he' hne => hno e' he' hne⟩)
    obtain ⟨e', he', hne, hd⟩ := this
    by_cases he'D : e' ∈ del E I
    · exact hd (hiso e' he'D hne)
    · have hd' : ¬ Disjoint e' I := fun hdis => he'D (mem_del.2 ⟨he', hdis⟩)
      have he'F := hinF e' he' hd'
      obtain ⟨u, hue, hue'⟩ := Finset.not_disjoint_iff.1 hd
      have huI : u ∉ I := fun huI => Finset.disjoint_left.1 (mem_del.1 heD).2 hue huI
      have huf : u ∈ fE := by
        by_contra huf; exact huI (Finset.mem_sdiff.2 ⟨subset_verts he'F hue', huf⟩)
      exact (hiso fE hfdel (Ne.symm hef)) |> fun hdis =>
        Finset.disjoint_left.1 hdis hue huf
  have hgood : Good E := by
    refine h.good_of_reduction (E' := del E I) (X := X) ?_ (h.L.mono (del_subset _ _))
      (h.F7.mono (del_subset _ _)) (h.K.mono (del_subset _ _)) ?_ ?_
    · unfold sz; omega
    · intro T hT e he
      by_cases hd : Disjoint e I
      · obtain ⟨u, hu⟩ := hT e (mem_del.2 ⟨he, hd⟩)
        exact ⟨u, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).1,
          Finset.mem_union_left _ (Finset.mem_inter.1 hu).2⟩⟩
      · have heF := hinF e he hd
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 heF
        have hne : e0 ≠ f0 := by rintro rfl; exact hd (mem_del.1 hfdel).2
        obtain ⟨j, hj⟩ := hcov e0 he0 hne
        obtain ⟨hje, hjX⟩ := Finset.mem_inter.1 hj
        exact ⟨g j, Finset.mem_inter.2 ⟨Finset.mem_image_of_mem g hje,
          Finset.mem_union_right _ (Finset.mem_image_of_mem g hjX)⟩⟩
    · have hXc : X.card = 3 := by rw [hX, Finset.card_image_of_injective _ hg, hX0c]
      rw [hXc]
      unfold wt
      rw [h.hE_eq_zero]
      omega
  exact h.bad ⟨hgood, fun _ hne => absurd hexc hne⟩

end MinCex

end OpenProblemsLab.HYK
