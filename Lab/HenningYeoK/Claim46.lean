import Lab.HenningYeoK.Claim44
import Lab.HenningYeo.F7Copy
import Lab.HenningYeoK.LocalDel
import Lab.HenningYeoK.Ext10
import Lab.HenningYeoK.Pendant
import Lab.HenningYeoK.HrDisp

/-!
# Henning–Yeo Claim 4.6 and the end of Claim 4

Here `H₃ = (H - {v₁, v₂}) + S₀` contains a copy `R` of `F₇` (lines `ln g k`) with `S₀ = ln g l`,
and `R` is not a union of components of `H₃` (Claim 4.5, proved separately). We show that
`H₃ - r` (`r` the centre of `R`) contains `F₇` (Claim 4.6) and then derive a contradiction.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

namespace MinCex

variable {E : Finset (Finset α)}

/-- A good hypergraph `E'` of smaller size whose transversals extend by `k` vertices. -/
lemma no_plus (h : MinCex E) {E' : Finset (Finset α)} (k : ℕ) (hs : sz E' < sz E)
    (hL : IsL3 E') (hF : F7Free E') (hK : No3Reg E')
    (hT : ∀ T, IsTransversal E' T → ∃ T₀ : Finset α, T₀.card ≤ T.card + k ∧ IsTransversal E T₀)
    (hw : wt E' + 17000 * k + 1021 ≤ wt E) : False := by
  obtain ⟨T, hT', hTw⟩ := (h.ih E' hs hL hF hK).1
  obtain ⟨T₀, hc, hT₀⟩ := hT T hT'
  exact h.no_strict hT₀ (by omega)

end MinCex


/-- The configuration of Claims 4.5–4.6. -/
structure FCfg (E : Finset (Finset α)) (x v₁ v₂ : α) (e₁ e₂ S₀ : Finset α) (g : Fin 7 → α)
    (l : Fin 5) : Prop where
  L : Leaf E x v₁ v₂ e₁ e₂
  h : MinCex E
  hS0 : S₀ ⊆ (e₁ ∪ e₂) \ {v₁, v₂}
  hc : S₀.card = 3
  hg : Function.Injective g
  hln : ∀ k, ln g k ∈ insert S₀ (del E {v₁, v₂})
  hl : ln g l = S₀

/-- The edges of the copy of `F₇` (irreducible: unfolding it makes elaboration compute with
`Finset.univ`). -/
@[irreducible] def cop (g : Fin 7 → α) : Finset (Finset α) := Finset.univ.image (ln g)

lemma mem_cop {g : Fin 7 → α} {f : Finset α} : f ∈ cop g ↔ ∃ k, ln g k = f := by simp [cop]

lemma mem_verts_cop {g : Fin 7 → α} {u : α} : u ∈ verts (cop g) ↔ ∃ i, g i = u := by
  rw [mem_verts]
  constructor
  · rintro ⟨f, hf, huf⟩
    obtain ⟨k, rfl⟩ := mem_cop.1 hf
    obtain ⟨i, -, rfl⟩ := mem_ln_iff.1 huf
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨k, -, hk⟩ := F7_centre_line i
    exact ⟨ln g k, mem_cop.2 ⟨k, rfl⟩, Finset.mem_image_of_mem g hk⟩

namespace FCfg

variable {E : Finset (Finset α)} {x v₁ v₂ : α} {e₁ e₂ S₀ : Finset α} {g : Fin 7 → α} {l : Fin 5}

set_option quotPrecheck false in
local notation "Hs" => del E ({v₁, v₂} : Finset _)
set_option quotPrecheck false in
local notation "H3" => insert S₀ (del E ({v₁, v₂} : Finset _))

lemma S0_not_Hs (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : S₀ ∉ Hs := by
  intro hS
  have := C.L.claim43 C.h hS
  rw [Finset.inter_eq_left.2 C.hS0, C.hc] at this
  omega

lemma card_H3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : (H3).card = (Hs).card + 1 :=
  Finset.card_insert_of_notMem C.S0_not_Hs

lemma ln_Hs (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {k : Fin 5} (hk : k ≠ l) : ln g k ∈ Hs := by
  refine (Finset.mem_insert.1 (C.hln k)).resolve_left fun h' => hk ?_
  rw [← C.hl] at h'
  exact (ln_inj C.hg).1 h'

lemma F7_Hs (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : F7Free (Hs) := C.h.F7.mono (del_subset _ _)

lemma hE_H3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : hE (H3) = 0 := by
  have hsub : isoEdges (H3) ⊆ ∅ := by
    intro f hf
    have hf' := isoEdges_subset _ hf
    rcases Finset.mem_insert.1 hf' with rfl | hfs
    · obtain ⟨k, hkl, hmeet⟩ := F7_meet l
      exfalso; apply hmeet
      rw [← ln_disj C.hg, C.hl]
      exact ((Finset.mem_filter.1 hf).2 _ (C.hln k)
        (fun h' => hkl ((ln_inj C.hg).1 (h'.trans C.hl.symm)))).symm
    · have h0 := C.L.claim42 C.h
      rw [hE, Finset.card_eq_zero] at h0
      have : f ∈ isoEdges (Hs) := Finset.mem_filter.2 ⟨hfs, fun g' hg' hne =>
        (Finset.mem_filter.1 hf).2 g' (Finset.mem_insert_of_mem hg') hne⟩
      rw [h0] at this; exact this
  exact Finset.card_eq_zero.2 (Finset.subset_empty.1 hsub)

lemma L3_H3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : IsL3 (H3) := C.L.H3_L3 C.h C.hS0 C.hc

lemma verts_H3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) :
    (verts (H3)).card + 3 ≤ (verts E).card := C.L.card_verts_H3 C.hS0

lemma card_Hs (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : (Hs).card + 3 = E.card := C.L.card_del12 C.h.L

/-- A transversal of `H₃` containing a vertex of `S₀` extends to `H` by one vertex. -/
lemma cover3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {T : Finset α} (hT : IsTransversal (H3) T)
    {s : α} (hs : s ∈ T) (hsS : s ∈ S₀) : ∃ v, IsTransversal E (insert v T) :=
  C.L.cover (fun f hf => hT f (Finset.mem_insert_of_mem hf)) hs (Finset.mem_sdiff.1 (C.hS0 hsS)).1

lemma wt_E (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : wt E = 4009 * (verts E).card + 3990 * E.card :=
  Leaf.wt_eq C.h

lemma g_verts (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (i : Fin 7) : g i ∈ verts (H3) :=
  mem_verts.2 (by
    obtain ⟨k, -, hk⟩ := F7_centre_line i
    exact ⟨ln g k, C.hln k, Finset.mem_image_of_mem g hk⟩)

lemma sz_lt (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {F : Finset (Finset α)} (hF : F ⊆ H3) :
    sz F < sz E := by
  have h1 := Finset.card_le_card hF
  have h2 := Finset.card_le_card (verts_mono hF)
  have := C.verts_H3; have := C.card_H3; have := C.card_Hs
  unfold sz; omega


lemma ln_ne (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {k k' : Fin 5} (h : k ≠ k') : ln g k ≠ ln g k' :=
  fun h' => h ((ln_inj C.hg).1 h')

/-! ### The failing sub-case of Claim 4.6: local pictures -/

/-- The local edges: the lines `j ≠ l`, `{x, v₁, v₂}`, `e₁`, `e₂`. -/
def locE (g : Fin 7 → α) (l : Fin 5) (x v₁ v₂ : α) (e₁ e₂ : Finset α) : Finset (Finset α) :=
  (Finset.univ.erase l).image (ln g) ∪ {{x, v₁, v₂}, e₁, e₂}

lemma mem_locE_line {j : Fin 5} (hj : j ≠ l) : ln g j ∈ locE g l x v₁ v₂ e₁ e₂ :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩)

lemma special (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {f : Finset α} (hf : f ∈ E) (hfs : f ∉ Hs) :
    f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hno
  push Not at hno
  exact hfs (C.L.mem_del12.2 ⟨hf, hno.1, hno.2.1, hno.2.2⟩)

lemma locE_sub (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) : locE g l x v₁ v₂ e₁ e₂ ⊆ E := by
  intro f hf
  rcases Finset.mem_union.1 hf with hf | hf
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
    exact del_subset _ _ (C.ln_Hs (Finset.ne_of_mem_erase hj))
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    exacts [C.L.he, C.L.e1E, C.L.e2E]

/-- A local edge of `H - {v₁, v₂}` is a line of the copy. -/
lemma locE_cop (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {f : Finset α}
    (hf : f ∈ locE g l x v₁ v₂ e₁ e₂) (hfs : f ∈ Hs) : f ∈ cop g := by
  rcases Finset.mem_union.1 hf with hf | hf
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hf
    exact mem_cop.2 ⟨j, rfl⟩
  · obtain ⟨-, h0, h1, h2⟩ := C.L.mem_del12.1 hfs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> contradiction

lemma loc_r (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hd : deg (H3) (g 0) = 3) {f : Finset α}
    (hf : f ∈ E) (h0 : g 0 ∈ f) : f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  by_cases hfs : f ∈ Hs
  · have hlines : ({ln g 0, ln g 1, ln g 2} : Finset (Finset α)) ⊆ (H3).filter (g 0 ∈ ·) := by
      intro f hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;>
        exact Finset.mem_filter.2 ⟨C.hln _, (mem_ln C.hg).2 (by decide)⟩
    have h3l : ({ln g 0, ln g 1, ln g 2} : Finset (Finset α)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, C.ln_ne (by decide), C.ln_ne (by decide),
        C.ln_ne (by decide), rfl⟩
    have heq : (H3).filter (g 0 ∈ ·) = {ln g 0, ln g 1, ln g 2} := by
      symm; refine Finset.eq_of_subset_of_card_le hlines ?_
      rw [h3l]; unfold deg at hd; omega
    have : f ∈ (H3).filter (g 0 ∈ ·) := Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hfs, h0⟩
    rw [heq] at this
    have hne : ∀ j, f = ln g j → j ≠ l := fun j hj hjl => C.S0_not_Hs (by rw [← C.hl, ← hjl, ← hj]; exact hfs)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h' | h' | h' <;> exact h' ▸ mem_locE_line (hne _ h')
  · exact C.special hf hfs

lemma loc_M (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hd : deg (H3) (g 0) = 3) {k : Fin 5}
    (hkI : ln g k ∈ isoEdges (del (H3) {g 0})) {j : Fin 7} (hj : j ∈ F7L k) {f : Finset α}
    (hf : f ∈ E) (hjf : g j ∈ f) : f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  by_cases hfs : f ∈ Hs
  · by_cases h0 : g 0 ∈ f
    · exact C.loc_r hd hf h0
    have hfd : f ∈ del (H3) {g 0} :=
      mem_del.2 ⟨Finset.mem_insert_of_mem hfs, Finset.disjoint_singleton_right.2 h0⟩
    by_cases hfk : f = ln g k
    · subst hfk
      exact mem_locE_line fun hkl => C.S0_not_Hs (by rw [← C.hl, ← hkl]; exact hfs)
    · exact absurd hjf (Finset.disjoint_left.1 ((Finset.mem_filter.1 hkI).2 f hfd hfk)
        ((mem_ln C.hg).2 hj))
  · exact C.special hf hfs

lemma loc_x (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {f : Finset α} (hf : f ∈ E) (hx : x ∈ f) :
    f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  rw [eq_of_deg_one C.L.dx C.L.he Leaf.x_e hf hx]
  exact Finset.mem_union_right _ (by simp)

lemma loc_v1 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {f : Finset α} (hf : f ∈ E) (hv : v₁ ∈ f) :
    f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  refine Finset.mem_union_right _ ?_
  rcases C.L.at1 f hf hv with rfl | rfl <;> simp

lemma loc_v2 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) {f : Finset α} (hf : f ∈ E) (hv : v₂ ∈ f) :
    f ∈ locE g l x v₁ v₂ e₁ e₂ := by
  refine Finset.mem_union_right _ ?_
  rcases C.L.at2 f hf hv with rfl | rfl <;> simp

/-- Every vertex of the copy is the centre, on `ln g k`, or on the other non-centre line. -/
lemma F7_split : ∀ k : Fin 5, (k = 3 ∨ k = 4) → ∀ i : Fin 7, i = 0 ∨ i ∈ F7L k ∨ i ∈ Mp k := by
  decide

/-- **Closing a local picture.** If the labelled local edges have a favorable local check for
every outdeg pattern that meets the other non-centre line, the sub-case is impossible. -/
lemma finish {n : ℕ} (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g))
    (hd : deg (H3) (g 0) = 3) {k : Fin 5} (hk : k = 3 ∨ k = 4)
    (hkI : ln g k ∈ isoEdges (del (H3) {g 0}))
    (φ : Fin n → α) (hφ : Function.Injective φ) (emb : Fin 7 → Fin n)
    (hemb : ∀ i, φ (emb i) = g i) (a b c : Fin n) (ha : φ a = x) (hb : φ b = v₁) (hc : φ c = v₂)
    (A₁ A₂ : Finset (Fin n)) (he1 : e₁ = (insert b A₁).image φ) (he2 : e₂ = (insert c A₂).image φ)
    (out : Finset (Fin n))
    (hcls : ∀ i, i ∉ out → i = emb 0 ∨ (∃ j ∈ F7L k, i = emb j) ∨ i = a ∨ i = b ∨ i = c)
    (hMp : ∀ j ∈ Mp k, emb j ∈ out)
    (htab : ∀ pos ⊆ out, (pos ∩ (Mp k).image emb).Nonempty →
      ∃ Q X₀, LocalCheck (hrL emb a b c l A₁ A₂) pos pos Q X₀) : False := by
  have hline : ∀ j : Fin 5, ((F7L j).image emb).image φ = ln g j := fun j => by
    rw [Finset.image_image]; unfold ln; congr 1; funext i; exact hemb i
  -- the labelled local edges are exactly `locE`
  have hLimg : ∀ f, f ∈ locE g l x v₁ v₂ e₁ e₂ ↔ ∃ e ∈ hrL emb a b c l A₁ A₂, f = e.image φ := by
    intro f
    constructor
    · intro hf
      rcases Finset.mem_union.1 hf with hf | hf
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
        exact ⟨(F7L j).image emb, Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩),
          (hline j).symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact ⟨{a, b, c}, Finset.mem_union_right _ (by simp), by simp [ha, hb, hc]⟩
        · exact ⟨insert b A₁, Finset.mem_union_right _ (by simp), he1⟩
        · exact ⟨insert c A₂, Finset.mem_union_right _ (by simp), he2⟩
    · rintro ⟨e, he, rfl⟩
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
        rw [hline j]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        refine Finset.mem_union_right _ ?_
        rcases he with rfl | rfl | rfl
        · simp [ha, hb, hc]
        · rw [← he1]; simp
        · rw [← he2]; simp
  -- pinned labels lie only on local edges
  have hpin : ∀ i, i ∉ out → ∀ f ∈ E, φ i ∈ f → f ∈ locE g l x v₁ v₂ e₁ e₂ := by
    intro i hi f hf hif
    rcases hcls i hi with rfl | ⟨j, hj, rfl⟩ | rfl | rfl | rfl
    · rw [hemb] at hif; exact C.loc_r hd hf hif
    · rw [hemb] at hif; exact C.loc_M hd hkI hj hf hif
    · rw [ha] at hif; exact C.loc_x hf hif
    · rw [hb] at hif; exact C.loc_v1 hf hif
    · rw [hc] at hif; exact C.loc_v2 hf hif
  classical
  set pos := out.filter (fun i => ∃ f ∈ E, f ∉ locE g l x v₁ v₂ e₁ e₂ ∧ φ i ∈ f) with hpos
  have hnotloc : ∀ f, (∀ e ∈ hrL emb a b c l A₁ A₂, f ≠ e.image φ) → f ∉ locE g l x v₁ v₂ e₁ e₂ :=
    fun f hf hfl => by obtain ⟨e, he, rfl⟩ := (hLimg _).1 hfl; exact hf e he rfl
  let P : LocPic E n :=
    { φ := φ, inj := hφ, L := hrL emb a b c l A₁ A₂, out := pos
      hL := fun e he => C.locE_sub ((hLimg _).2 ⟨e, he, rfl⟩)
      hout := fun f hf hfl i hif => by
        have hfl' := hnotloc f hfl
        have hio : i ∈ out := by
          by_contra hio; exact hfl' (hpin i hio f hf hif)
        exact Finset.mem_filter.2 ⟨hio, f, hf, hfl', hif⟩
      pos := pos
      hpos := fun i hi => by
        obtain ⟨-, f, hf, hfl, hif⟩ := Finset.mem_filter.1 hi
        exact ⟨f, hf, fun e he h' => hfl ((hLimg _).2 ⟨e, he, h'⟩), hif⟩ }
  -- some vertex of the other non-centre line has an outside edge (else `R` is closed in `H₃`)
  have hne : (pos ∩ (Mp k).image emb).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    apply hnc
    refine ⟨fun f hf => by obtain ⟨j, rfl⟩ := mem_cop.1 hf; exact C.hln j, fun f hf hmeet => ?_⟩
    rcases Finset.mem_insert.1 hf with rfl | hfs
    · exact mem_cop.2 ⟨l, C.hl⟩
    obtain ⟨u, huf, hu⟩ := Finset.not_disjoint_iff.1 hmeet
    obtain ⟨i, rfl⟩ := mem_verts_cop.1 hu
    have hfE := del_subset _ _ hfs
    refine C.locE_cop ?_ hfs
    rcases F7_split k hk i with rfl | hi | hi
    · exact C.loc_r hd hfE huf
    · exact C.loc_M hd hkI hi hfE huf
    · by_contra hfl
      have : emb i ∈ pos ∩ (Mp k).image emb :=
        Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hMp i hi, f, hfE, hfl, by rw [hemb]; exact huf⟩,
          Finset.mem_image_of_mem _ hi⟩
      rw [hno] at this; exact Finset.notMem_empty _ this
  obtain ⟨Q, X₀, hQX⟩ := htab pos (Finset.filter_subset _ _) hne
  exact P.no_local C.h Q X₀ hQX

/-- Vertices of the copy are not `x, v₁, v₂`. -/
lemma g_ne (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (i : Fin 7) : g i ≠ x ∧ g i ≠ v₁ ∧ g i ≠ v₂ := by
  have hw := C.g_verts i
  rw [verts_insert, Finset.mem_union] at hw
  rcases hw with hw | hw
  · obtain ⟨-, h1, h2, h3⟩ := C.L.S_sub (C.hS0 hw); exact ⟨h1, h2, h3⟩
  · obtain ⟨-, h1, h2, h3⟩ := C.L.verts_del12_sub hw; exact ⟨h1, h2, h3⟩

/-- Labelled shapes of `e₁, e₂`: given labels `P` covering `S = (e₁ ∪ e₂) \ {v₁, v₂}`. -/
lemma shape {n : ℕ} (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (φ : Fin n → α) (hφ : Function.Injective φ)
    (b c : Fin n) (hb : φ b = v₁) (hc : φ c = v₂) (P : Finset (Fin n)) (hbP : b ∉ P) (hcP : c ∉ P)
    (hP : ∀ u ∈ (e₁ ∪ e₂) \ {v₁, v₂}, ∃ i ∈ P, φ i = u) :
    e₁ = (insert b (P.filter (φ · ∈ e₁))).image φ ∧ e₂ = (insert c (P.filter (φ · ∈ e₂))).image φ ∧
      (P.filter (φ · ∈ e₁)).card = 2 ∧ (P.filter (φ · ∈ e₂)).card = 2 ∧
      (P.filter (φ · ∈ e₁) ∩ P.filter (φ · ∈ e₂)).card ≤ 1 := by
  have L := C.L; have h := C.h
  have hv2e1 := L.v2_not_e1 h.L
  have hv1e2 := L.v1_not_e2 h.L
  have he1 : e₁ = (insert b (P.filter (φ · ∈ e₁))).image φ := by
    ext u
    constructor
    · intro hu
      by_cases hu1 : u = v₁
      · exact Finset.mem_image.2 ⟨b, Finset.mem_insert_self _ _, hb.trans hu1.symm⟩
      · have huS : u ∈ (e₁ ∪ e₂) \ {v₁, v₂} := by
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          exact ⟨Or.inl hu, hu1, fun h' => hv2e1 (h' ▸ hu)⟩
        obtain ⟨i, hi, rfl⟩ := hP u huS
        exact Finset.mem_image.2 ⟨i, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, hu⟩), rfl⟩
    · intro hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hb]; exact L.v1e1
      · exact (Finset.mem_filter.1 hi).2
  have he2 : e₂ = (insert c (P.filter (φ · ∈ e₂))).image φ := by
    ext u
    constructor
    · intro hu
      by_cases hu2 : u = v₂
      · exact Finset.mem_image.2 ⟨c, Finset.mem_insert_self _ _, hc.trans hu2.symm⟩
      · have huS : u ∈ (e₁ ∪ e₂) \ {v₁, v₂} := by
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            not_or]
          exact ⟨Or.inr hu, fun h' => hv1e2 (h' ▸ hu), hu2⟩
        obtain ⟨i, hi, rfl⟩ := hP u huS
        exact Finset.mem_image.2 ⟨i, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hi, hu⟩), rfl⟩
    · intro hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hc]; exact L.v2e2
      · exact (Finset.mem_filter.1 hi).2
  have hc1 : (P.filter (φ · ∈ e₁)).card = 2 := by
    have := h.L.card3 _ L.e1E
    rw [he1, Finset.card_image_of_injective _ hφ,
      Finset.card_insert_of_notMem (fun h' => hbP (Finset.mem_filter.1 h').1)] at this
    omega
  have hc2 : (P.filter (φ · ∈ e₂)).card = 2 := by
    have := h.L.card3 _ L.e2E
    rw [he2, Finset.card_image_of_injective _ hφ,
      Finset.card_insert_of_notMem (fun h' => hcP (Finset.mem_filter.1 h').1)] at this
    omega
  refine ⟨he1, he2, hc1, hc2, ?_⟩
  have hlin := h.L.linear e₁ L.e1E e₂ L.e2E (L.e12 h.L)
  rw [← Finset.card_image_of_injective _ hφ]
  refine le_trans (Finset.card_le_card fun u hu => ?_) hlin
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hi
  exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2⟩

lemma S0_sub_union {n : ℕ} (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (φ : Fin n → α)
    (emb : Fin 7 → Fin n) (hemb : ∀ i, φ (emb i) = g i) (P : Finset (Fin n))
    (hPe : ∀ j ∈ F7L l, emb j ∈ P) :
    (F7L l).image emb ⊆ P.filter (φ · ∈ e₁) ∪ P.filter (φ · ∈ e₂) := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  have hgS : g j ∈ (e₁ ∪ e₂) \ {v₁, v₂} := C.hS0 (by rw [← C.hl]; exact (mem_ln C.hg).2 hj)
  rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hgS).1 with h' | h'
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hPe j hj, by rw [hemb]; exact h'⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hPe j hj, by rw [hemb]; exact h'⟩)

lemma cls10 : ∀ k : Fin 5, (k = 3 ∨ k = 4) → ∀ i : Fin 10, i ∉ (Mp k).image emb7 →
    i = emb7 0 ∨ (∃ j ∈ F7L k, i = emb7 j) ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide

lemma cls11 : ∀ k : Fin 5, (k = 3 ∨ k = 4) → ∀ i : Fin 11, i ∉ insert 10 ((Mp k).image emb11) →
    i = emb11 0 ∨ (∃ j ∈ F7L k, i = emb11 j) ∨ i = 7 ∨ i = 8 ∨ i = 9 := by decide

lemma emb7_mem_iff : ∀ j : Fin 7, ∀ l : Fin 5, emb7 j ∈ (F7L l).image emb7 ↔ j ∈ F7L l := by decide
lemma emb11_mem_iff : ∀ j : Fin 7, ∀ l : Fin 5, emb11 j ∈ (F7L l).image emb11 ↔ j ∈ F7L l := by
  decide

/-- Sub-case `|S| = 3`, `S₀ ≠ ln g k`. -/
lemma case3 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g))
    (hd : deg (H3) (g 0) = 3) {k : Fin 5} (hk : k = 3 ∨ k = 4)
    (hkI : ln g k ∈ isoEdges (del (H3) {g 0})) (hS : (e₁ ∪ e₂) \ {v₁, v₂} ⊆ S₀) (hlk : l ≠ k) :
    False := by
  have L := C.L
  have hinj := ext10_injective C.hg L.x1 L.x2 L.v12 (fun i => (C.g_ne i).1)
    (fun i => (C.g_ne i).2.1) (fun i => (C.g_ne i).2.2)
  set φ := ext10 g x v₁ v₂ with hφ
  set P := (F7L l).image emb7 with hPdef
  have hbP : (8 : Fin 10) ∉ P := by
    rw [hPdef]; exact (by decide : ∀ l : Fin 5, (8 : Fin 10) ∉ (F7L l).image emb7) l
  have hcP : (9 : Fin 10) ∉ P := by
    rw [hPdef]; exact (by decide : ∀ l : Fin 5, (9 : Fin 10) ∉ (F7L l).image emb7) l
  have hP : ∀ u ∈ (e₁ ∪ e₂) \ {v₁, v₂}, ∃ i ∈ P, φ i = u := by
    intro u hu
    have := hS hu
    rw [← C.hl] at this
    obtain ⟨j, hj, rfl⟩ := mem_ln_iff.1 this
    exact ⟨emb7 j, Finset.mem_image_of_mem _ hj, ext10_emb _ _ _ _ j⟩
  obtain ⟨he1, he2, hc1, hc2, hint⟩ := C.shape φ hinj 8 9 (ext10_8 _ _ _ _) (ext10_9 _ _ _ _) P
    hbP hcP hP
  have hsub := C.S0_sub_union φ emb7 (ext10_emb _ _ _ _) P (fun j hj => Finset.mem_image_of_mem _ hj)
  refine C.finish hnc hd hk hkI φ hinj emb7 (ext10_emb _ _ _ _) 7 8 9 (ext10_7 _ _ _ _)
    (ext10_8 _ _ _ _) (ext10_9 _ _ _ _) _ _ he1 he2 ((Mp k).image emb7) (cls10 k hk)
    (fun j hj => Finset.mem_image_of_mem _ hj) ?_
  intro pos hpos hne
  exact hr_tab10 hk (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hc1⟩)
    (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hc2⟩) (Finset.mem_powerset.2 hpos)
    ⟨hsub, hint, hlk, hpos, hne⟩

/-- `Fin 11` labelling: the copy, then `x, v₁, v₂, z`. -/
def ext11 (g : Fin 7 → α) (x v₁ v₂ z : α) (i : Fin 11) : α :=
  if h : (i : ℕ) < 7 then g ⟨i, h⟩ else if (i : ℕ) = 7 then x else if (i : ℕ) = 8 then v₁
  else if (i : ℕ) = 9 then v₂ else z

omit [DecidableEq α] in
lemma ext11_emb (g : Fin 7 → α) (x v₁ v₂ z : α) (i : Fin 7) : ext11 g x v₁ v₂ z (emb11 i) = g i := by
  simp [ext11, emb11, i.isLt]

omit [DecidableEq α] in
@[simp] lemma ext11_7 (g : Fin 7 → α) (x v₁ v₂ z : α) : ext11 g x v₁ v₂ z 7 = x := by simp [ext11]
omit [DecidableEq α] in
@[simp] lemma ext11_8 (g : Fin 7 → α) (x v₁ v₂ z : α) : ext11 g x v₁ v₂ z 8 = v₁ := by simp [ext11]
omit [DecidableEq α] in
@[simp] lemma ext11_9 (g : Fin 7 → α) (x v₁ v₂ z : α) : ext11 g x v₁ v₂ z 9 = v₂ := by simp [ext11]
omit [DecidableEq α] in
@[simp] lemma ext11_10 (g : Fin 7 → α) (x v₁ v₂ z : α) : ext11 g x v₁ v₂ z 10 = z := by simp [ext11]

omit [DecidableEq α] in
lemma ext11_injective {g : Fin 7 → α} (hg : Function.Injective g) {x v₁ v₂ z : α}
    (h1 : x ≠ v₁) (h2 : x ≠ v₂) (h12 : v₁ ≠ v₂) (hzx : z ≠ x) (hz1 : z ≠ v₁) (hz2 : z ≠ v₂)
    (hx : ∀ i, g i ≠ x) (hv1 : ∀ i, g i ≠ v₁) (hv2 : ∀ i, g i ≠ v₂) (hz : ∀ i, g i ≠ z) :
    Function.Injective (ext11 g x v₁ v₂ z) := by
  intro i j hij
  have hi := i.isLt; have hj := j.isLt
  unfold ext11 at hij
  apply Fin.ext
  split_ifs at hij <;>
    first
    | omega
    | exact Fin.mk.inj_iff.1 (hg hij)
    | exact absurd hij (hx _)
    | exact absurd hij.symm (hx _)
    | exact absurd hij (hv1 _)
    | exact absurd hij.symm (hv1 _)
    | exact absurd hij (hv2 _)
    | exact absurd hij.symm (hv2 _)
    | exact absurd hij (hz _)
    | exact absurd hij.symm (hz _)
    | exact absurd hij h1
    | exact absurd hij.symm h1
    | exact absurd hij h2
    | exact absurd hij.symm h2
    | exact absurd hij h12
    | exact absurd hij.symm h12
    | exact absurd hij hzx
    | exact absurd hij.symm hzx
    | exact absurd hij hz1
    | exact absurd hij.symm hz1
    | exact absurd hij hz2
    | exact absurd hij.symm hz2

/-- A point off a line `l` is collinear (on another line) with some point of `l`. -/
lemma F7_off2 : ∀ l : Fin 5, ∀ j : Fin 7, j ∉ F7L l →
    ∃ s ∈ F7L l, ∃ k : Fin 5, k ≠ l ∧ j ∈ F7L k ∧ s ∈ F7L k := by decide

/-- Sub-case `|S| = 4`. -/
lemma case4 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g))
    (hd : deg (H3) (g 0) = 3) {k : Fin 5} (hk : k = 3 ∨ k = 4)
    (hkI : ln g k ∈ isoEdges (del (H3) {g 0})) (hS : ¬ (e₁ ∪ e₂) \ {v₁, v₂} ⊆ S₀) : False := by
  have L := C.L; have h := C.h
  obtain ⟨z, hzS, hzS0⟩ := Finset.not_subset.1 hS
  obtain ⟨-, hzx, hz1, hz2⟩ := L.S_sub hzS
  -- `S = S₀ ∪ {z}`
  have hScard : ((e₁ ∪ e₂) \ {v₁, v₂}).card ≤ 4 := by
    have hsub : (e₁ ∪ e₂) \ {v₁, v₂} ⊆ e₁.erase v₁ ∪ e₂.erase v₂ := by
      intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hu
      rcases hu.1 with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hu.2.1, h'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hu.2.2, h'⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_erase_of_mem L.v1e1, Finset.card_erase_of_mem L.v2e2, h.L.card3 _ L.e1E,
      h.L.card3 _ L.e2E]
  have hSeq : (e₁ ∪ e₂) \ {v₁, v₂} = insert z S₀ := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hzS C.hS0) ?_
    rw [Finset.card_insert_of_notMem hzS0, C.hc]; omega
  -- `z` is not on the copy (Claim 4.3)
  have hzg : ∀ i, g i ≠ z := by
    intro j hj
    have hjl : j ∉ F7L l := fun h' => hzS0 (by rw [← C.hl, ← hj]; exact (mem_ln C.hg).2 h')
    obtain ⟨s, hs, k', hk'l, hjk', hsk'⟩ := F7_off2 l j hjl
    have h43 := L.claim43 h (C.ln_Hs hk'l)
    have hsj : s ≠ j := fun h' => hjl (h' ▸ hs)
    have hsub : ({g j, g s} : Finset α) ⊆ ln g k' ∩ ((e₁ ∪ e₂) \ {v₁, v₂}) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact Finset.mem_inter.2 ⟨(mem_ln C.hg).2 hjk', hj ▸ hzS⟩
      · exact Finset.mem_inter.2 ⟨(mem_ln C.hg).2 hsk', C.hS0 (by rw [← C.hl]; exact (mem_ln C.hg).2 hs)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h' => hsj (C.hg h').symm)] at this
    omega
  have hinj := ext11_injective C.hg L.x1 L.x2 L.v12 hzx hz1 hz2 (fun i => (C.g_ne i).1)
    (fun i => (C.g_ne i).2.1) (fun i => (C.g_ne i).2.2) hzg
  set φ := ext11 g x v₁ v₂ z with hφ
  set P := insert 10 ((F7L l).image emb11) with hPdef
  have hbP : (8 : Fin 11) ∉ P := by
    rw [hPdef]; exact (by decide : ∀ l : Fin 5, (8 : Fin 11) ∉ insert 10 ((F7L l).image emb11)) l
  have hcP : (9 : Fin 11) ∉ P := by
    rw [hPdef]; exact (by decide : ∀ l : Fin 5, (9 : Fin 11) ∉ insert 10 ((F7L l).image emb11)) l
  have hP : ∀ u ∈ (e₁ ∪ e₂) \ {v₁, v₂}, ∃ i ∈ P, φ i = u := by
    intro u hu
    rw [hSeq] at hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact ⟨10, Finset.mem_insert_self _ _, ext11_10 _ _ _ _ _⟩
    · rw [← C.hl] at hu
      obtain ⟨j, hj, rfl⟩ := mem_ln_iff.1 hu
      exact ⟨emb11 j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj), ext11_emb _ _ _ _ _ j⟩
  obtain ⟨he1, he2, hc1, hc2, hint⟩ := C.shape φ hinj 8 9 (ext11_8 _ _ _ _ _) (ext11_9 _ _ _ _ _) P
    hbP hcP hP
  have hsub := C.S0_sub_union φ emb11 (ext11_emb _ _ _ _ _) P
    (fun j hj => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj))
  have h10 : (10 : Fin 11) ∈ P.filter (φ · ∈ e₁) ∪ P.filter (φ · ∈ e₂) := by
    rcases Finset.mem_union.1 (Finset.mem_sdiff.1 hzS).1 with h' | h'
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by
        rw [hφ, ext11_10]; exact h'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by
        rw [hφ, ext11_10]; exact h'⟩)
  refine C.finish hnc hd hk hkI φ hinj emb11 (ext11_emb _ _ _ _ _) 7 8 9 (ext11_7 _ _ _ _ _)
    (ext11_8 _ _ _ _ _) (ext11_9 _ _ _ _ _) _ _ he1 he2 (insert 10 ((Mp k).image emb11))
    (cls11 k hk) (fun j hj => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)) ?_
  intro pos hpos hne
  exact hr_tab11 hk (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hc1⟩)
    (Finset.mem_powersetCard.2 ⟨Finset.filter_subset _ _, hc2⟩) (Finset.mem_powerset.2 hpos)
    ⟨hsub, hint, h10, hpos, hne⟩

/-- Sub-case (b): `|S| = 3` and `S₀ = ln g k`. Then `H` contains a pendant `H₁₀`/`H₁₀'` attached
through the other non-centre line, with inner leaf `x`: impossible by (P0). -/
lemma caseb (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hd : deg (H3) (g 0) = 3) {k : Fin 5}
    (hk : k = 3 ∨ k = 4) (hkI : ln g k ∈ isoEdges (del (H3) {g 0}))
    (hS : (e₁ ∪ e₂) \ {v₁, v₂} ⊆ S₀) (hlk : l = k) : False := by
  have L := C.L
  have h := C.h
  have hvS0 : ∀ v, (v = v₁ ∨ v = v₂) → v ∉ S₀ := by
    rintro v hv h'
    have := (Finset.mem_sdiff.1 (C.hS0 h')).2
    rcases hv with rfl | rfl <;> simp at this
  have sub1 : e₁.erase v₁ ⊆ S₀ := fun w hw => hS (Finset.mem_sdiff.2
    ⟨Finset.mem_union_left _ (Finset.mem_of_mem_erase hw), by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Finset.ne_of_mem_erase hw, fun h' => L.v2_not_e1 h.L (h' ▸ Finset.mem_of_mem_erase hw)⟩⟩)
  have sub2 : e₂.erase v₂ ⊆ S₀ := fun w hw => hS (Finset.mem_sdiff.2
    ⟨Finset.mem_union_right _ (Finset.mem_of_mem_erase hw), by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h' => L.v1_not_e2 h.L (h' ▸ Finset.mem_of_mem_erase hw), Finset.ne_of_mem_erase hw⟩⟩)
  obtain ⟨bα, hbS, he1, -⟩ := edge_form (h.L.card3 _ L.e1E) L.v1e1 sub1 C.hc (hvS0 v₁ (Or.inl rfl))
  obtain ⟨aα, haS, he2, -⟩ := edge_form (h.L.card3 _ L.e2E) L.v2e2 sub2 C.hc (hvS0 v₂ (Or.inr rfl))
  have hab : aα ≠ bα := by
    rintro rfl
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1
      (by rw [Finset.card_erase_of_mem haS, C.hc]; norm_num : 1 < (S₀.erase aα).card)
    have hp1 : p ∈ e₁ := by rw [he1]; exact Finset.mem_insert_of_mem hp
    have hq1 : q ∈ e₁ := by rw [he1]; exact Finset.mem_insert_of_mem hq
    have hp2 : p ∈ e₂ := by rw [he2]; exact Finset.mem_insert_of_mem hp
    have hq2 : q ∈ e₂ := by rw [he2]; exact Finset.mem_insert_of_mem hq
    exact L.e12 h.L (h.L.eq_of_two L.e1E L.e2E hpq hp1 hq1 hp2 hq2)
  have haS' : aα ∈ ln g l := by rw [C.hl]; exact haS
  have hbS' : bα ∈ ln g l := by rw [C.hl]; exact hbS
  obtain ⟨a', ha', rfl⟩ := mem_ln_iff.1 haS'
  obtain ⟨b', hb', rfl⟩ := mem_ln_iff.1 hbS'
  have hab' : a' ≠ b' := fun h' => hab (h' ▸ rfl)
  have hinj := ext10_injective C.hg L.x1 L.x2 L.v12 (fun i => (C.g_ne i).1)
    (fun i => (C.g_ne i).2.1) (fun i => (C.g_ne i).2.2)
  set F := (gadget l a' b').image (fun e => e.image (ext10 g x v₁ v₂)) with hFdef
  have hFloc : F = locE g l x v₁ v₂ e₁ e₂ := by
    rw [hFdef, gadget_image C.hg, C.hl, ← he1, ← he2]; rfl
  -- the attaching line: the other non-centre line
  obtain ⟨m, hm, hml, hmMp⟩ : ∃ m : Fin 5, m ≠ l ∧ (m = 3 ∨ m = 4) ∧ F7L m = Mp k := by
    subst hlk; rcases hk with rfl | rfl
    · exact ⟨4, by decide, Or.inr rfl, rfl⟩
    · exact ⟨3, by decide, Or.inl rfl, rfl⟩
  have hfF : ln g m ∈ F := hFloc ▸ mem_locE_line hm
  have hP : IsPendant E F (ln g m) := by
    refine ⟨hFloc ▸ C.locE_sub, ⟨l, a', b', ha', hb', hab', ext10 g x v₁ v₂, hinj, rfl⟩, hfF, ?_⟩
    intro e he heF
    rw [Finset.disjoint_left]
    intro u hue huI
    obtain ⟨huF, hum⟩ := Finset.mem_sdiff.1 huI
    obtain ⟨i, rfl⟩ := mem_verts_copy huF
    apply heF
    rw [hFloc]
    have hi := i.isLt
    by_cases h7 : (i : ℕ) < 7
    · have hgi : ext10 g x v₁ v₂ i = g ⟨i, h7⟩ := by simp [ext10, h7]
      rw [hgi] at hue hum
      rcases F7_split k hk ⟨i, h7⟩ with h0 | hM | hM'
      · rw [h0] at hue; exact C.loc_r hd he hue
      · exact C.loc_M hd hkI hM he hue
      · exact absurd ((mem_ln C.hg).2 (hmMp ▸ hM')) hum
    · have : i = 7 ∨ i = 8 ∨ i = 9 := by omega
      rcases this with rfl | rfl | rfl
      · rw [ext10_7] at hue; exact C.loc_x he hue
      · rw [ext10_8] at hue; exact C.loc_v1 he hue
      · rw [ext10_9] at hue; exact C.loc_v2 he hue
  have hxF : ({x, v₁, v₂} : Finset α) ∈ F := by
    rw [hFloc]; exact Finset.mem_union_right _ (by simp)
  have hxm : x ∉ ln g m := fun h' => by
    obtain ⟨j, -, hj⟩ := mem_ln_iff.1 h'; exact (C.g_ne j).1 hj
  have hdF : deg F x = 1 := by
    have h1 : deg F x ≤ deg E x := Finset.card_le_card (Finset.filter_subset_filter _ (hFloc ▸ C.locE_sub))
    have h2 : 0 < deg F x := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hxF, Leaf.x_e⟩⟩
    rw [L.dx] at h1; omega
  exact h.no_pendant hP (subset_verts hxF Leaf.x_e) hxm hdF

/-- **Claim 4.6, failing sub-case**: `deg r = 3` and a non-centre line `ln g k`
(`k = 3, 4`) is an isolated edge of `H₃ - r`. Seat 2's case split (b)–(e). -/
lemma hr_fail (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g))
    (hd : deg (H3) (g 0) = 3) {k : Fin 5} (hk : k = 3 ∨ k = 4)
    (hkI : ln g k ∈ isoEdges (del (H3) {g 0})) : False := by
  by_cases hS : (e₁ ∪ e₂) \ {v₁, v₂} ⊆ S₀
  · by_cases hlk : l = k
    · exact C.caseb hd hk hkI hS hlk
    · exact C.case3 hnc hd hk hkI hS hlk
  · exact C.case4 hnc hd hk hkI hS

/-- **Claim 4.6**: if `R` is not a union of components of `H₃`, then `H₃ - r` contains `F₇`. -/
lemma claim46 (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g)) :
    ¬ F7Free (del (H3) {g 0}) := by
  intro hF
  have hrv : g 0 ∈ verts (H3) := C.g_verts 0
  have hn : (verts (del (H3) {g 0})).card < (verts (H3)).card := card_verts_del_singleton_lt hrv
  have hcd : (del (H3) {g 0}).card + deg (H3) (g 0) = (H3).card := card_del_singleton _ _
  have hlines : ({ln g 0, ln g 1, ln g 2} : Finset (Finset α)) ⊆ (H3).filter (g 0 ∈ ·) := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;>
      exact Finset.mem_filter.2 ⟨C.hln _, (mem_ln C.hg).2 (by decide)⟩
  have h3l : ({ln g 0, ln g 1, ln g 2} : Finset (Finset α)).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, C.ln_ne (by decide), C.ln_ne (by decide), C.ln_ne (by decide),
      rfl⟩
  have hd3 : 3 ≤ deg (H3) (g 0) := by
    unfold deg; rw [← h3l]; exact Finset.card_le_card hlines
  have hl34 : ∀ k : Fin 5, (k = 3 ∨ k = 4) → ln g k ∈ del (H3) {g 0} := by
    rintro k hk
    refine mem_del.2 ⟨C.hln k, Finset.disjoint_singleton_right.2 fun h' => ?_⟩
    rw [mem_ln C.hg] at h'
    rcases hk with rfl | rfl <;> revert h' <;> decide
  set I := isoEdges (del (H3) {g 0}) with hI
  -- an isolated edge meeting `ln g 3 ∪ ln g 4` is one of these lines
  have hsplit : I ⊆ I.filter (fun e => e = ln g 3 ∨ e = ln g 4) ∪
      I.filter (fun e => Disjoint e (ln g 3 ∪ ln g 4)) := by
    intro e he
    by_cases hd : Disjoint e (ln g 3 ∪ ln g 4)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨he, hd⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, ?_⟩)
      obtain ⟨u, hue, hu⟩ := Finset.not_disjoint_iff.1 hd
      have key : ∀ k : Fin 5, (k = 3 ∨ k = 4) → u ∈ ln g k → e = ln g k := by
        intro k hk huk
        by_contra hne
        exact Finset.disjoint_left.1 ((Finset.mem_filter.1 he).2 _ (hl34 k hk) (Ne.symm hne))
          hue huk
      rcases Finset.mem_union.1 hu with hu | hu
      · exact Or.inl (key 3 (Or.inl rfl) hu)
      · exact Or.inr (key 4 (Or.inr rfl) hu)
  have hB : (nbr (H3) {g 0} \ (ln g 3 ∪ ln g 4)).card + 2 * 3 ≤ 2 * deg (H3) (g 0) := by
    rw [← h3l]
    refine card_nbr_sdiff_le C.L3_H3.card3 (g 0) (fun f hf => ?_) _ ?_
    · have := hlines hf
      rw [Finset.mem_filter] at this
      exact mem_hit.2 ⟨this.1, Finset.not_disjoint_iff.2 ⟨g 0, this.2, Finset.mem_singleton_self _⟩⟩
    · intro f hf u huf hu0
      have hf' := hlines hf
      have : ∃ k, f = ln g k := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      obtain ⟨k, rfl⟩ := this
      obtain ⟨i, -, rfl⟩ := mem_ln_iff.1 huf
      have hi : i ≠ 0 := fun h' => hu0 (h' ▸ rfl)
      rcases F7_noncentre i hi with h' | h'
      · exact Finset.mem_union_left _ ((mem_ln C.hg).2 h')
      · exact Finset.mem_union_right _ ((mem_ln C.hg).2 h')
  have h2 : (I.filter (fun e => Disjoint e (ln g 3 ∪ ln g 4))).card ≤
      (nbr (H3) {g 0} \ (ln g 3 ∪ ln g 4)).card := by
    refine card_le_of_disjoint_meet (fun a ha b hb hab =>
      isoEdges_pairwise (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab) _ ?_
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨u, hue, hun⟩ := Finset.not_disjoint_iff.1 (iso_del_meets_nbr C.hE_H3 he.1)
    exact ⟨u, Finset.mem_inter.2 ⟨hue, Finset.mem_sdiff.2 ⟨hun, Finset.disjoint_left.1 he.2 hue⟩⟩⟩
  -- if both lines `3, 4` are isolated, then `deg r ≥ 4` (else `R` is closed)
  have hboth : ln g 3 ∈ I → ln g 4 ∈ I → 4 ≤ deg (H3) (g 0) := by
    intro h3 h4
    by_contra hlt
    have hfilt : (H3).filter (g 0 ∈ ·) = {ln g 0, ln g 1, ln g 2} := by
      symm; refine Finset.eq_of_subset_of_card_le hlines ?_
      rw [h3l]; unfold deg at hlt; omega
    apply hnc
    refine ⟨fun f hf => ?_, fun f hf hmeet => ?_⟩
    · obtain ⟨k, rfl⟩ := mem_cop.1 hf; exact C.hln k
    obtain ⟨u, huf, hu⟩ := Finset.not_disjoint_iff.1 hmeet
    obtain ⟨i, rfl⟩ := mem_verts_cop.1 hu
    by_cases hr : g 0 ∈ f
    · have : f ∈ (H3).filter (g 0 ∈ ·) := Finset.mem_filter.2 ⟨hf, hr⟩
      rw [hfilt] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> exact mem_cop.2 ⟨_, rfl⟩
    · have hfr : f ∈ del (H3) {g 0} := mem_del.2 ⟨hf, Finset.disjoint_singleton_right.2 hr⟩
      have hi : i ≠ 0 := fun h' => hr (h' ▸ huf)
      have key : ∀ k : Fin 5, ln g k ∈ I → i ∈ F7L k → f ∈ cop g := by
        intro k hk hik
        by_contra hfc
        have hne : f ≠ ln g k := fun h' => hfc (h' ▸ mem_cop.2 ⟨k, rfl⟩)
        exact Finset.disjoint_left.1 ((Finset.mem_filter.1 hk).2 f hfr hne)
          ((mem_ln C.hg).2 hik) huf
      rcases F7_noncentre i hi with h' | h'
      · exact key 3 h3 h'
      · exact key 4 h4 h'
  have hbound : hE (del (H3) {g 0}) + 10 < 4 * deg (H3) (g 0) := by
    have hle := Finset.card_le_card hsplit
    have hu := Finset.card_union_le (I.filter (fun e => e = ln g 3 ∨ e = ln g 4))
      (I.filter (fun e => Disjoint e (ln g 3 ∪ ln g 4)))
    have hI' : hE (del (H3) {g 0}) = I.card := rfl
    by_cases hb : ln g 3 ∈ I ∧ ln g 4 ∈ I
    · have h1 : (I.filter (fun e => e = ln g 3 ∨ e = ln g 4)).card ≤ 2 := by
        refine (Finset.card_le_card (fun e he => ?_)).trans (Finset.card_le_two (a := ln g 3)
          (b := ln g 4))
        rw [Finset.mem_filter] at he
        rcases he.2 with rfl | rfl <;> simp
      have := hboth hb.1 hb.2
      omega
    · have h1 : (I.filter (fun e => e = ln g 3 ∨ e = ln g 4)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb'
        rw [Finset.mem_filter] at ha hb'
        rcases ha.2 with rfl | rfl <;> rcases hb'.2 with rfl | rfl
        · rfl
        · exact absurd ⟨ha.1, hb'.1⟩ hb
        · exact absurd ⟨hb'.1, ha.1⟩ hb
        · rfl
      omega
  refine C.h.no_plus (E' := del (H3) {g 0}) 2 (C.sz_lt (del_subset _ _))
    (C.L3_H3.mono (del_subset _ _)) hF ((C.L.H3_K C.h C.hS0 C.hc).mono (del_subset _ _)) ?_ ?_
  · intro T hT
    have hT' := hT.of_del
    obtain ⟨s, hsT, hsS⟩ : ∃ s ∈ T ∪ {g 0}, s ∈ S₀ := by
      by_cases hr : g 0 ∈ S₀
      · exact ⟨g 0, Finset.mem_union_right _ (Finset.mem_singleton_self _), hr⟩
      · obtain ⟨s, hs⟩ := hT S₀ (mem_del.2 ⟨Finset.mem_insert_self _ _,
          Finset.disjoint_singleton_right.2 hr⟩)
        rw [Finset.mem_inter] at hs
        exact ⟨s, Finset.mem_union_left _ hs.2, hs.1⟩
    obtain ⟨v, hv⟩ := C.cover3 hT' hsT hsS
    refine ⟨insert v (T ∪ {g 0}), ?_, hv⟩
    have := Finset.card_union_le T {g 0}
    have := Finset.card_insert_le v (T ∪ {g 0})
    simp only [Finset.card_singleton] at *
    omega
  · have := C.verts_H3; have := C.card_H3; have := C.card_Hs; have := C.wt_E
    by_cases hcase : deg (H3) (g 0) = 3 ∧ hE (del (H3) {g 0}) = 1
    · -- the only failing case: `deg r = 3` and one non-centre line is isolated in `H₃ - r`
      exfalso
      obtain ⟨k, hk, hkI⟩ : ∃ k : Fin 5, (k = 3 ∨ k = 4) ∧ ln g k ∈ I := by
        by_contra hno
        push Not at hno
        have h0 : I.filter (fun e => e = ln g 3 ∨ e = ln g 4) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro e he (rfl | rfl)
          · exact hno 3 (Or.inl rfl) he
          · exact hno 4 (Or.inr rfl) he
        have hsub2 : I ⊆ I.filter (fun e => Disjoint e (ln g 3 ∪ ln g 4)) := by
          intro e he
          rcases Finset.mem_union.1 (hsplit he) with h' | h'
          · rw [h0] at h'; simp at h'
          · exact h'
        have hle := Finset.card_le_card hsub2
        have hI' : hE (del (H3) {g 0}) = I.card := rfl
        omega
      exact C.hr_fail hnc hcase.1 hk hkI
    · rw [not_and_or] at hcase
      unfold wt; omega


lemma F7_third : ∀ a b : Fin 5, a ≠ b → 0 ∈ F7L a → 0 ∈ F7L b →
    ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ 0 ∈ F7L c := by decide +kernel

/-- In `F - s`, the vertices of a copy of `F₇` other than `s` (when `s` is not the centre) lie in
no isolated edge. -/
lemma cov_copy {F : Finset (Finset α)} {g : Fin 7 → α} (hg : Function.Injective g)
    (hln : ∀ k, ln g k ∈ F) {i : Fin 7} (hi : i ≠ 0) :
    ∀ u ∈ (Finset.univ.image g).erase (g i), ∀ e ∈ isoEdges (del F {g i}), u ∉ e := by
  intro u hu
  obtain ⟨hui, hu⟩ := Finset.mem_erase.1 hu
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
  have hji : j ≠ i := fun h' => hui (h' ▸ rfl)
  obtain ⟨k, k', hkk, hik, hik', hjk, hmeet⟩ := F7_cov i hi j hji
  have hdel : ∀ k, i ∉ F7L k → ln g k ∈ del F {g i} := fun k hk =>
    mem_del.2 ⟨hln k, Finset.disjoint_singleton_right.2 fun h' => hk ((mem_ln hg).1 h')⟩
  exact not_mem_iso_of_meet (hdel k hik) (hdel k' hik') (fun h' => hkk ((ln_inj hg).1 h'))
    (by rwa [ln_disj hg]) ((mem_ln hg).2 hjk)

/-- **End of Claim 4**: the configuration is impossible once `R` is not closed. -/
lemma claim4_end (C : FCfg E x v₁ v₂ e₁ e₂ S₀ g l) (hnc : ¬ IsClosed (H3) (cop g)) : False := by
  have h46 := C.claim46 hnc
  rw [F7Free_iff] at h46
  push Not at h46
  obtain ⟨g', hg', hall⟩ := h46
  change ∀ j, ln g' j ∈ del (H3) {g 0} at hall
  have hall3 : ∀ j, ln g' j ∈ H3 := fun j => del_subset _ _ (hall j)
  obtain ⟨l', hl'⟩ : ∃ l', ln g' l' = S₀ := by
    by_contra hne
    push Not at hne
    have := C.F7_Hs
    rw [F7Free_iff] at this
    exact this g' hg' fun j => (Finset.mem_insert.1 (hall3 j)).resolve_left (hne j)
  have hS0r : g 0 ∉ S₀ := by
    have := hall l'
    rw [hl', mem_del, Finset.disjoint_singleton_right] at this
    exact this.2
  -- a vertex `s₀ = g i = g' i'` of `S₀`
  obtain ⟨s₀, hs0⟩ : S₀.Nonempty := Finset.card_pos.1 (by rw [C.hc]; norm_num)
  obtain ⟨i, hil, rfl⟩ := mem_ln_iff.1 (C.hl ▸ hs0 : s₀ ∈ ln g l)
  have hi0 : i ≠ 0 := fun h' => hS0r (h' ▸ hs0)
  obtain ⟨i', hil', hgi'⟩ := mem_ln_iff.1 (hl' ▸ hs0 : g i ∈ ln g' l')
  obtain ⟨k0, hk00, hik0⟩ := F7_centre_line i
  obtain ⟨k', hk'l', hik'⟩ := F7L_two l' i' hil'
  have hCl : ln g k0 ∈ H3 := C.hln k0
  have hF0 : ln g' k' ∈ H3 := hall3 k'
  have hs_S0 : g i ∈ S₀ := hs0
  have hs_Cl : g i ∈ ln g k0 := (mem_ln C.hg).2 hik0
  have hs_F0 : g i ∈ ln g' k' := hgi' ▸ (mem_ln hg').2 hik'
  have hr_Cl : g 0 ∈ ln g k0 := (mem_ln C.hg).2 hk00
  have hr_F0 : g 0 ∉ ln g' k' := by
    have := hall k'; rw [mem_del, Finset.disjoint_singleton_right] at this; exact this.2
  have n1 : S₀ ≠ ln g k0 := fun h' => hS0r (h' ▸ hr_Cl)
  have n2 : S₀ ≠ ln g' k' := by rw [← hl']; exact fun h' => hk'l' ((ln_inj hg').1 h').symm
  have n3 : ln g k0 ≠ ln g' k' := fun h' => hr_F0 (h' ▸ hr_Cl)
  -- `H' = H₃ - s₀`
  have hsv : g i ∈ verts (H3) := C.g_verts i
  have hn : (verts (del (H3) {g i})).card < (verts (H3)).card := card_verts_del_singleton_lt hsv
  have hcd : (del (H3) {g i}).card + deg (H3) (g i) = (H3).card := card_del_singleton _ _
  have hF : F7Free (del (H3) {g i}) := by
    refine C.F7_Hs.mono fun f hf => ?_
    rw [mem_del, Finset.disjoint_singleton_right] at hf
    exact (Finset.mem_insert.1 hf.1).resolve_left fun h' => hf.2 (h' ▸ hs_S0)
  have hhit : ∀ f ∈ H3, g i ∈ f → f ∈ hit (H3) {g i} := fun f hf hsf =>
    mem_hit.2 ⟨hf, Finset.not_disjoint_iff.2 ⟨g i, hsf, Finset.mem_singleton_self _⟩⟩
  have hCR := cov_copy C.hg C.hln hi0
  have hbound : 983 * hE (del (H3) {g i}) + 11005 ≤ 3990 * deg (H3) (g i) := by
    by_cases hi' : i' = 0
    · -- `s₀` is the centre of the second copy: degree at least 4
      subst hi'
      obtain ⟨k'', h1, h2, hk''⟩ := F7_third l' k' hk'l'.symm hil' hik'
      have hF1 : ln g' k'' ∈ H3 := hall3 k''
      have hs_F1 : g i ∈ ln g' k'' := hgi' ▸ (mem_ln hg').2 hk''
      have hr_F1 : g 0 ∉ ln g' k'' := by
        have := hall k''; rw [mem_del, Finset.disjoint_singleton_right] at this; exact this.2
      have n4 : S₀ ≠ ln g' k'' := by rw [← hl']; exact fun h' => h1 ((ln_inj hg').1 h').symm
      have n5 : ln g k0 ≠ ln g' k'' := fun h' => hr_F1 (h' ▸ hr_Cl)
      have n6 : ln g' k' ≠ ln g' k'' := fun h' => h2 ((ln_inj hg').1 h').symm
      have hd4 : 4 ≤ deg (H3) (g i) := by
        have hsub : ({S₀, ln g k0, ln g' k', ln g' k''} : Finset (Finset α)) ⊆
            (H3).filter (g i ∈ ·) := by
          intro f hf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl | rfl
          · exact Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hs_S0⟩
          · exact Finset.mem_filter.2 ⟨hCl, hs_Cl⟩
          · exact Finset.mem_filter.2 ⟨hF0, hs_F0⟩
          · exact Finset.mem_filter.2 ⟨hF1, hs_F1⟩
        have hc4 : ({S₀, ln g k0, ln g' k', ln g' k''} : Finset (Finset α)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair n6]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n3, n5⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨n1, n2, n4⟩
        unfold deg; rw [← hc4]; exact Finset.card_le_card hsub
      have hh := hE_del_le C.hE_H3 {g i} _ hCR
      have hc := card_nbr_sdiff_le C.L3_H3.card3 (g i) (B := {S₀, ln g k0})
        (fun f hf => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact hhit _ (Finset.mem_insert_self _ _) hs_S0
          · exact hhit _ hCl hs_Cl) ((Finset.univ.image g).erase (g i)) (by
          intro f hf u huf hus
          refine Finset.mem_erase.2 ⟨hus, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · rw [← C.hl] at huf; obtain ⟨j, -, rfl⟩ := mem_ln_iff.1 huf; simp
          · obtain ⟨j, -, rfl⟩ := mem_ln_iff.1 huf; simp)
      rw [Finset.card_pair n1] at hc
      omega
    · have hCR0 := cov_copy hg' hall3 hi'
      rw [hgi'] at hCR0
      have hh := hE_del_le C.hE_H3 {g i} (((Finset.univ.image g).erase (g i)) ∪
        ((Finset.univ.image g').erase (g i))) (fun u hu => by
          rcases Finset.mem_union.1 hu with hu | hu
          · exact hCR u hu
          · exact hCR0 u hu)
      have hc := card_nbr_sdiff_le C.L3_H3.card3 (g i) (B := {S₀, ln g k0, ln g' k'})
        (fun f hf => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl | rfl
          · exact hhit _ (Finset.mem_insert_self _ _) hs_S0
          · exact hhit _ hCl hs_Cl
          · exact hhit _ hF0 hs_F0) (((Finset.univ.image g).erase (g i)) ∪
            ((Finset.univ.image g').erase (g i))) (by
          intro f hf u huf hus
          simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with hf | hf | hf <;> rw [hf] at huf
          · rw [← C.hl] at huf; obtain ⟨j, -, rfl⟩ := mem_ln_iff.1 huf
            exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hus, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          · obtain ⟨j, -, rfl⟩ := mem_ln_iff.1 huf
            exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hus, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
          · obtain ⟨j, -, rfl⟩ := mem_ln_iff.1 huf
            exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hus, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩))
      rw [Finset.card_eq_three.2 ⟨_, _, _, n1, n2, n3, rfl⟩] at hc
      omega
  refine C.h.no_plus (E' := del (H3) {g i}) 2 (C.sz_lt (del_subset _ _))
    (C.L3_H3.mono (del_subset _ _)) hF ((C.L.H3_K C.h C.hS0 C.hc).mono (del_subset _ _)) ?_ ?_
  · intro T hT
    obtain ⟨v, hv⟩ := C.cover3 hT.of_del (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      hs_S0
    refine ⟨insert v (T ∪ {g i}), ?_, hv⟩
    have := Finset.card_union_le T {g i}
    have := Finset.card_insert_le v (T ∪ {g i})
    simp only [Finset.card_singleton] at *
    omega
  · have := C.verts_H3; have := C.card_H3; have := C.card_Hs; have := C.wt_E
    unfold wt; omega

end FCfg

end OpenProblemsLab.HYK
