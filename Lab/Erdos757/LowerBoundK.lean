import Lab.HenningYeoK.Theorem6
import Lab.Erdos757.ConjectureA

/-!
# Erdős #757: `9001/17000 ≤ sSup`

An improvement of the unconditional `9/17` lower bound (`Lab.Erdos757.Unconditional`). From
`HYK.theorem6K` (`Lab.HenningYeoK`: the Henning–Yeo argument redone with weights
`4009/3990/983`, giving `17000 τ ≤ 4009 n + 3990 m + 983 h` for linear `F₇`-free hypergraphs
with no nonempty 3-regular sub-hypergraph) and the sparsity of progression hypergraphs of `(4,5)`-sets
(`apEdges_sparse`: every `S` with `|S| ≥ 2` spans at most `|S| − 2` progressions):

* class K: a 3-regular `Q` has `|Q| = |V(Q)|` edges inside `V(Q)`, against sparsity;
* `3990 m + 983 h ≤ 3990 n`: isolated edges use `3` vertices each, and the rest spans at most as
  many edges as vertices;

so `17000 τ ≤ 7999 n` and every `(4,5)`-set has a Sidon subset of size `≥ 9001 n / 17000`.
-/

namespace OpenProblemsLab.E757.LowerBoundK

open OpenProblemsLab.HY OpenProblemsLab.E757.LowerBound OpenProblemsLab.E757.ConjA

/-- Progression hypergraphs are in class K. -/
lemma apEdges_no3reg {F : Finset ℝ} (h : Is45 (F : Set ℝ)) : HYK.No3Reg (apEdges F) := by
  intro Q hQ hne
  by_contra hall
  push Not at hall
  have h3 : ∀ e ∈ Q, e.card = 3 := fun e he => (apEdges_spec (hQ he)).2
  have hsum := sum_deg h3
  rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul] at hsum
  have hQV : Q.card = (verts Q).card := by omega
  obtain ⟨e, he⟩ := hne
  have hV3 : 3 ≤ (verts Q).card := by
    have := Finset.card_le_card (subset_verts he); rw [h3 e he] at this; exact this
  have hsp := apEdges_sparse h (verts Q) (by omega)
  have hsub : Q ⊆ (apEdges F).filter (· ⊆ verts Q) := fun e he =>
    Finset.mem_filter.2 ⟨hQ he, subset_verts he⟩
  have := Finset.card_le_card hsub
  omega

/-- `3990 m + 983 h ≤ 3990 n` for sparse 3-uniform hypergraphs. -/
lemma weight_le_of {E : Finset (Finset ℝ)} (h3 : ∀ e ∈ E, e.card = 3) (hsp : Sparse E) :
    3990 * E.card + 983 * hE E ≤ 3990 * (verts E).card := by
  have hEc : E.card = hE E + (E \ isoEdges E).card := by
    rw [Finset.card_sdiff_of_subset (isoEdges_subset E), hE]
    have := Finset.card_le_card (isoEdges_subset E)
    omega
  have hvI := card_verts_isoEdges h3
  have hdisj := disjoint_verts_sdiff_isoEdges (E := E)
  have hcover : verts (isoEdges E) ∪ verts (E \ isoEdges E) ⊆ verts E :=
    Finset.union_subset (verts_mono (isoEdges_subset E)) (verts_mono Finset.sdiff_subset)
  have hn := Finset.card_le_card hcover
  rw [Finset.card_union_of_disjoint hdisj] at hn
  have hRc : (E \ isoEdges E).card ≤ (verts (E \ isoEdges E)).card := by
    rcases (E \ isoEdges E).eq_empty_or_nonempty with hRe | ⟨e, he⟩
    · rw [hRe]; simp
    · have hV3 : 3 ≤ (verts (E \ isoEdges E)).card := by
        have := Finset.card_le_card (subset_verts he)
        rw [h3 e (Finset.sdiff_subset he)] at this; exact this
      have hs := hsp (verts (E \ isoEdges E)) (by omega)
      have hsub : E \ isoEdges E ⊆ E.filter (· ⊆ verts (E \ isoEdges E)) := fun e he =>
        Finset.mem_filter.2 ⟨Finset.sdiff_subset he, subset_verts he⟩
      have := Finset.card_le_card hsub
      omega
  omega

/-- Every `(4,5)`-set has a Sidon subset of size at least `9001|A|/17000`. -/
theorem isAdmissible_9001 : Erdos757.IsAdmissible (9001 / 17000) := by
  intro A hA h45
  obtain ⟨F, rfl⟩ : ∃ F : Finset ℝ, (F : Set ℝ) = A := ⟨hA.toFinset, hA.coe_toFinset⟩
  have h : Is45 (F : Set ℝ) := h45
  have hL : IsL3 (apEdges F) := ⟨fun e he => (apEdges_spec he).2, apEdges_linear h⟩
  have hF7 : HY.F7Free (apEdges F) := apEdges_F7Free h
  obtain ⟨T₀, hT₀, hw⟩ := HYK.theorem6K (apEdges F) hL hF7 (apEdges_no3reg h)
  obtain ⟨T, hTdef⟩ : ∃ T, T = T₀ ∩ F := ⟨_, rfl⟩
  have hTF : T ⊆ F := hTdef ▸ Finset.inter_subset_right
  have hcov : ∀ e ∈ apEdges F, ∃ x ∈ T, x ∈ e := by
    intro e he
    obtain ⟨x, hx⟩ := hT₀ e he
    obtain ⟨hxe, hxT⟩ := Finset.mem_inter.1 hx
    exact ⟨x, hTdef ▸ Finset.mem_inter.2 ⟨hxT, (apEdges_spec he).1 hxe⟩, hxe⟩
  have hvF : verts (apEdges F) ⊆ F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_verts.1 hx
    exact (apEdges_spec he).1 hxe
  have hbound : 17000 * T.card ≤ 7999 * F.card := by
    have h1 := Finset.card_le_card (hTdef ▸ Finset.inter_subset_left : T ⊆ T₀)
    have h2 := Finset.card_le_card hvF
    have h3 := weight_le_of (fun e he => (apEdges_spec he).2) (apEdges_sparse h)
    unfold HYK.wt at hw
    omega
  refine ⟨((F \ T : Finset ℝ) : Set ℝ), Finset.coe_subset.2 Finset.sdiff_subset, ?_, ?_⟩
  · apply isSidon_of_free h Finset.sdiff_subset
    intro x hx y hy z hz hxy hyz hs
    have hxF := Finset.sdiff_subset hx
    have hyF := Finset.sdiff_subset hy
    have hzF := Finset.sdiff_subset hz
    obtain ⟨w, hwT, hw'⟩ := hcov {x, y, z} (mem_apEdges.2 ⟨x, y, z, hxF, hyF, hzF, hxy, hyz, hs, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.1 hx).2 hwT
    · exact (Finset.mem_sdiff.1 hy).2 hwT
    · exact (Finset.mem_sdiff.1 hz).2 hwT
  · rw [Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_sdiff_of_subset hTF]
    have hT : T.card ≤ F.card := Finset.card_le_card hTF
    rw [Nat.cast_sub hT]
    have h8 : ((17000 * T.card : ℕ) : ℝ) ≤ ((7999 * F.card : ℕ) : ℝ) := by exact_mod_cast hbound
    push_cast at h8
    linarith

/-- **Erdős #757**: `9001/17000 ≤ sSup`, unconditionally. -/
theorem nine001_le_sSup : 9001 / 17000 ≤ sSup {c : ℝ | Erdos757.IsAdmissible c} :=
  le_csSup ⟨4 / 7, fun _ hc => OpenProblemsLab.E757.FourSevenths.admissible_le hc⟩ isAdmissible_9001

/-- The upstream statement `erdos_757.variants.lowerBound` (`1/2 < sSup`), via `9001/17000`. -/
theorem erdos_757_lowerBound {_A : Set ℝ} :
    1 / (2 : ℝ) < sSup {c | Erdos757.IsAdmissible c} := by
  have := nine001_le_sSup
  linarith

/-- The wrapper has exactly the upstream type of `erdos_757.variants.lowerBound`. -/
example : type_of% @Erdos757.erdos_757.variants.lowerBound := @erdos_757_lowerBound

end OpenProblemsLab.E757.LowerBoundK
