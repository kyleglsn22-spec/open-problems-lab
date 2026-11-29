import Lab.Erdos757.Unconditional

/-!
# Erdős #757: `17τ ≤ 8n − 8` for `(4,5)`-sets with `n ≥ 4`

Applying Henning–Yeo Theorem 6 (`17τ ≤ 4n + 4m + h`, proved in `Lab/HenningYeo/`) directly,
instead of Theorem 7 (`17τ ≤ 5n + 3m`), gives a slightly sharper finite bound for the
progression hypergraph `H(F)` of a `(4,5)`-set `F`:

* every point is the middle of at most one progression, and the two end points of a nonempty
  family of progressions are never middles, so a nonempty family `E` of progressions in `F`
  has `|E| ≤ |V(E)| − 2` (`card_add_two_le`);
* split off the `h` isolated progressions (one transversal point each) and apply Theorem 6 to
  the rest, which has no isolated progressions.

Result (`exists_transversal_eightN`): `17τ ≤ 8n − 8`, so every `(4,5)`-set with `n ≥ 4` points
has a Sidon subset of size at least `n − ⌊(8n − 8)/17⌋` (`exists_sidon_eightN`).
Paper argument: `explorer/erdos757/IDEAS.md`, "What this pass established", item 1.
-/

namespace OpenProblemsLab.E757.EightN

open OpenProblemsLab.HY OpenProblemsLab.E757.LowerBound

/-- The middle point of a three-term progression `{x, y, z}` is `(x + y + z) / 3`. -/
noncomputable def mid (e : Finset ℝ) : ℝ := (∑ x ∈ e, x) / 3

lemma mid_eq {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hs : x + z = 2 * y) :
    mid {x, y, z} = y := by
  unfold mid
  have hx : x ∉ ({y, z} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by linarith, by linarith⟩
  rw [Finset.sum_insert hx, Finset.sum_pair (by linarith)]
  linarith

lemma mid_mem {F e : Finset ℝ} (he : e ∈ apEdges F) : mid e ∈ e := by
  obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 he
  rw [mid_eq hxy hyz hs]
  simp

/-- A nonempty family of progressions of a `(4,5)`-set misses at least two points of its
vertex set as middles, so `|E| + 2 ≤ |V(E)|`. -/
lemma card_add_two_le {F : Finset ℝ} (h : Is45 (F : Set ℝ)) {E : Finset (Finset ℝ)}
    (hE : E ⊆ apEdges F) (hne : E.Nonempty) : E.card + 2 ≤ (verts E).card := by
  obtain ⟨e₀, he₀⟩ := hne
  have hVne : (verts E).Nonempty := by
    obtain ⟨x, y, z, -, -, -, -, -, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    exact ⟨x, mem_verts.2 ⟨_, he₀, by simp⟩⟩
  set V := verts E
  set lo := V.min' hVne
  set hi := V.max' hVne
  -- every edge has a point strictly below and strictly above its middle
  have key : ∀ e ∈ E, mid e ∈ V ∧ mid e ≠ lo ∧ mid e ≠ hi := by
    intro e he
    obtain ⟨x, y, z, -, -, -, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
    rw [mid_eq hxy hyz hs]
    have hx : x ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hy : y ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he, by simp⟩
    refine ⟨hy, fun h' => ?_, fun h' => ?_⟩
    · have := V.min'_le x hx; linarith
    · have := V.le_max' z hz; linarith
  have hlohi : lo ≠ hi := by
    obtain ⟨x, y, z, -, -, -, hxy, hyz, -, rfl⟩ := mem_apEdges.1 (hE he₀)
    have hx : x ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have hz : z ∈ V := mem_verts.2 ⟨_, he₀, by simp⟩
    have := V.min'_le x hx
    have := V.le_max' z hz
    intro h'; linarith
  have hsub : E.card ≤ ((V.erase lo).erase hi).card := by
    refine Finset.card_le_card_of_injOn mid ?_ ?_
    · intro e he
      obtain ⟨h1, h2, h3⟩ := key e he
      exact Finset.mem_erase.2 ⟨h3, Finset.mem_erase.2 ⟨h2, h1⟩⟩
    · intro e he f hf hef
      obtain ⟨x, y, z, hx, hy, hz, hxy, hyz, hs, rfl⟩ := mem_apEdges.1 (hE he)
      obtain ⟨x', y', z', hx', hy', hz', hxy', hyz', hs', rfl⟩ := mem_apEdges.1 (hE hf)
      have hyy : y = y' := by
        have := hef; simp only [mid_eq hxy hyz hs, mid_eq hxy' hyz' hs'] at this; exact this
      subst hyy
      rcases weakSidon h hx hz hx' hz' (by linarith) (by linarith) (by linarith) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2; rfl
      · exact absurd h1 (by linarith)
  have hlo : lo ∈ V := V.min'_mem hVne
  have hhi : hi ∈ V.erase lo := Finset.mem_erase.2 ⟨hlohi.symm, V.max'_mem hVne⟩
  rw [Finset.card_erase_of_mem hhi, Finset.card_erase_of_mem hlo] at hsub
  have : 2 ≤ V.card := by
    have := Finset.card_le_card (Finset.insert_subset_iff.2 ⟨hlo, Finset.singleton_subset_iff.2 (V.max'_mem hVne)⟩)
    rwa [Finset.card_pair hlohi] at this
  omega

/-- Removing the isolated edges leaves no isolated edges. -/
lemma isoEdges_sdiff_eq_empty (E : Finset (Finset ℝ)) : isoEdges (E \ isoEdges E) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨heE0, hiso⟩ := Finset.mem_filter.1 he
  obtain ⟨heE, heI⟩ := Finset.mem_sdiff.1 heE0
  apply heI
  refine Finset.mem_filter.2 ⟨heE, fun f hf hfe => ?_⟩
  by_cases hfI : f ∈ isoEdges E
  · exact ((Finset.mem_filter.1 hfI).2 e heE (Ne.symm hfe)).symm
  · exact hiso f (Finset.mem_sdiff.2 ⟨hf, hfI⟩) hfe

/-- **`17τ ≤ 8n − 8`.** A `(4,5)`-set `F` with at least four points has a set `T ⊆ F` meeting
every three-term progression of `F` with `17|T| + 8 ≤ 8|F|`. -/
theorem exists_transversal_eightN {F : Finset ℝ} (h : Is45 (F : Set ℝ)) (hn : 4 ≤ F.card) :
    ∃ T ⊆ F, (∀ e ∈ apEdges F, ∃ x ∈ T, x ∈ e) ∧ 17 * T.card + 8 ≤ 8 * F.card := by
  set E := apEdges F
  have hL : IsL3 E := ⟨fun e he => (apEdges_spec he).2, apEdges_linear h⟩
  have hF7 : HY.F7Free E := apEdges_F7Free h
  have hEV : verts E ⊆ F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
    exact (apEdges_spec he).1 hxe
  set I := isoEdges E
  set E0 := E \ I
  -- one middle point per isolated progression
  set T1 := I.image mid
  have hT1F : T1 ⊆ F := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hx
    exact (apEdges_spec (isoEdges_subset E he)).1 (mid_mem (isoEdges_subset E he))
  have hT1c : T1.card ≤ I.card := Finset.card_image_le
  have hVI : (verts I).card = 3 * hE E := card_verts_isoEdges hL.card3
  have hVsum : (verts E0).card + (verts I).card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint disjoint_verts_sdiff_isoEdges.symm]
    exact Finset.card_le_card (Finset.union_subset
      ((verts_mono Finset.sdiff_subset).trans hEV) ((verts_mono (isoEdges_subset E)).trans hEV))
  have hIc : hE E = I.card := rfl
  by_cases hE0 : E0 = ∅
  · refine ⟨T1, hT1F, fun e he => ?_, ?_⟩
    · have heI : e ∈ I := by
        by_contra hn'
        have : e ∈ E0 := Finset.mem_sdiff.2 ⟨he, hn'⟩
        rw [hE0] at this; simp at this
      exact ⟨mid e, Finset.mem_image.2 ⟨e, heI, rfl⟩, mid_mem he⟩
    · omega
  · have hne : E0.Nonempty := Finset.nonempty_iff_ne_empty.2 hE0
    obtain ⟨T0, hT0, hw⟩ := theorem6 E0 (hL.mono Finset.sdiff_subset) (hF7.mono Finset.sdiff_subset)
    have hh0 : hE E0 = 0 := by
      unfold hE; rw [isoEdges_sdiff_eq_empty]; rfl
    have hm : E0.card + 2 ≤ (verts E0).card := card_add_two_le h Finset.sdiff_subset hne
    unfold wt at hw
    set T0' := T0 ∩ verts E0
    have hT0'c : T0'.card ≤ T0.card := Finset.card_le_card Finset.inter_subset_left
    refine ⟨T0' ∪ T1, Finset.union_subset
      (Finset.inter_subset_right.trans ((verts_mono Finset.sdiff_subset).trans hEV)) hT1F,
      fun e he => ?_, ?_⟩
    · by_cases heI : e ∈ I
      · exact ⟨mid e, Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, heI, rfl⟩), mid_mem he⟩
      · obtain ⟨x, hx⟩ := hT0.inter_verts e (Finset.mem_sdiff.2 ⟨he, heI⟩)
        exact ⟨x, Finset.mem_union_left _ (Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hx).1⟩
    · have := Finset.card_union_le T0' T1
      omega

/-- Every `(4,5)`-set with `n ≥ 4` points has a Sidon subset `S` with `17|S| ≥ 9n + 8`,
i.e. of size at least `n − ⌊(8n − 8)/17⌋`. -/
theorem exists_sidon_eightN {A : Set ℝ} (hA : A.Finite) (h45 : Is45 A) (hn : 4 ≤ A.ncard) :
    ∃ S ⊆ A, IsSidon S ∧ 9 * A.ncard + 8 ≤ 17 * S.ncard := by
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨hA.toFinset, hA.coe_toFinset⟩
  rw [Set.ncard_coe_finset] at hn ⊢
  obtain ⟨T, hTF, hcov, hbound⟩ := exists_transversal_eightN h45 hn
  refine ⟨((F \ T : Finset ℝ) : Set ℝ), Finset.coe_subset.2 Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h45 Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    obtain ⟨w, hwT, hw⟩ := hcov {x, y, z} (mem_apEdges.2 ⟨x, y, z, Finset.sdiff_subset hx,
      Finset.sdiff_subset hy, Finset.sdiff_subset hz, hxy, hyz, hs, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hwT
    · exact (Finset.mem_sdiff.1 hy).2 hwT
    · exact (Finset.mem_sdiff.1 hz).2 hwT
  · rw [Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTF]
    have := Finset.card_le_card hTF
    omega

end OpenProblemsLab.E757.EightN
