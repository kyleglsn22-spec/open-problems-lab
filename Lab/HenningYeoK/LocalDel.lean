import Lab.HenningYeoK.Count

/-!
# Local deletions with an unknown outside

A *local picture* of `E`: an injective labelling `φ : Fin n → α`, a set `L` of local edges
(all in `E`), and a set `out` of labels that may lie on non-local ("outside") edges; every other
label lies only on local edges. Deleting `X = φ '' X₀` then has a drop computable from the
local data alone (`LocalCheck`), counting isolated edges per vertex as in the paper:

* a local edge can be isolated only if it survives and meets no other surviving local edge;
* an outside isolated edge contains a vertex of `N(X)`: either a vertex of an outside hit edge
  (at most two per such edge, each worth `3990 − 2·983 > 0`) or a label in `out` lying on a hit
  local edge and on no surviving local edge.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

section Local

variable {n : ℕ}

/-- Surviving local edges. -/
def survL (L : Finset (Finset (Fin n))) (X₀ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  L.filter (fun e => Disjoint e X₀)

/-- Hit local edges. -/
def hitL (L : Finset (Finset (Fin n))) (X₀ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  L.filter (fun e => ¬ Disjoint e X₀)

/-- Labels that disappear: off `X₀`, not in `out`, on some local edge, all of them hit. -/
def goneL (L : Finset (Finset (Fin n))) (out X₀ : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ X₀).filter (fun i => i ∉ out ∧ (∃ e ∈ L, i ∈ e) ∧
    ∀ e ∈ L, i ∈ e → ¬ Disjoint e X₀)

/-- Surviving local edges that may be isolated. -/
def isoL (L : Finset (Finset (Fin n))) (X₀ : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (survL L X₀).filter (fun e => ∀ e' ∈ survL L X₀, e' ≠ e → Disjoint e e')

/-- Labels that may lie on an isolated edge of `H − X`: off `X₀`, on a hit local edge, and either
on a possibly isolated local edge or in `out` and on no surviving local edge. -/
def riskL (L : Finset (Finset (Fin n))) (out X₀ : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ X₀).filter (fun i => (∃ e ∈ L, i ∈ e ∧ ¬ Disjoint e X₀) ∧
    ((∃ e ∈ isoL L X₀, i ∈ e) ∨ (i ∈ out ∧ ∀ e ∈ L, i ∈ e → ¬ Disjoint e X₀)))

/-- Labels pairwise on a common local edge (so no outside edge holds two of them). -/
def CoLocal (L : Finset (Finset (Fin n))) (Q : Finset (Fin n)) : Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e

instance (L : Finset (Finset (Fin n))) (Q : Finset (Fin n)) : Decidable (CoLocal L Q) := by
  unfold CoLocal; infer_instance

/-- The local check (doubled, using Claim 2: an isolated edge of `H − X` has two vertices that
lost an incidence). `pos` are labels known to lie on an outside edge; `Q ⊆ X₀ ∩ pos` co-local
labels, giving `|Q|` distinct outside hit edges. -/
def LocalCheck (L : Finset (Finset (Fin n))) (out pos Q X₀ : Finset (Fin n)) : Prop :=
  (∀ i ∈ X₀, ∃ e ∈ L, i ∈ e) ∧ (hitL L X₀).Nonempty ∧ Q ⊆ X₀ ∩ pos ∧ CoLocal L Q ∧
    34000 * X₀.card + 983 * (riskL L out X₀).card + 2042 ≤
      8018 * (X₀.card + (goneL L out X₀).card) + 7980 * (hitL L X₀).card + 6014 * Q.card

instance (L : Finset (Finset (Fin n))) (out pos Q X₀ : Finset (Fin n)) :
    Decidable (LocalCheck L out pos Q X₀) := by unfold LocalCheck; infer_instance

end Local

/-- A local picture of `E`. -/
structure LocPic (E : Finset (Finset α)) (n : ℕ) where
  φ : Fin n → α
  inj : Function.Injective φ
  L : Finset (Finset (Fin n))
  out : Finset (Fin n)
  hL : ∀ e ∈ L, e.image φ ∈ E
  hout : ∀ f ∈ E, (∀ e ∈ L, f ≠ e.image φ) → ∀ i, φ i ∈ f → i ∈ out
  pos : Finset (Fin n)
  hpos : ∀ i ∈ pos, ∃ f ∈ E, (∀ e ∈ L, f ≠ e.image φ) ∧ φ i ∈ f

namespace LocPic

variable {E : Finset (Finset α)} {n : ℕ} (P : LocPic E n)

lemma mem_image_iff {i : Fin n} {s : Finset (Fin n)} : P.φ i ∈ s.image P.φ ↔ i ∈ s :=
  ⟨fun h => by obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h; exact P.inj hji ▸ hj,
    Finset.mem_image_of_mem _⟩

lemma disjoint_image_iff {s t : Finset (Fin n)} :
    Disjoint (s.image P.φ) (t.image P.φ) ↔ Disjoint s t := by
  constructor
  · intro h; rw [Finset.disjoint_left] at h ⊢
    exact fun i his hit => h (Finset.mem_image_of_mem _ his) (Finset.mem_image_of_mem _ hit)
  · intro h; rw [Finset.disjoint_left] at h ⊢
    intro u hu hu'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    exact h hi ((P.mem_image_iff).1 hu')

/-- Claim 2 in the form: no edge has two distinct vertices of degree 1. -/
lemma _root_.OpenProblemsLab.HYK.MinCex.no_two_leaves' (h : MinCex E) {f : Finset α} (hf : f ∈ E)
    {a b : α} (hab : a ≠ b) (ha : a ∈ f) (hb : b ∈ f) (hda : deg E a = 1) (hdb : deg E b = 1) :
    False := by
  have h3 := h.L.card3 f hf
  obtain ⟨c, hc⟩ : ((f.erase a).erase b).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, h3]; norm_num
  have hcb := Finset.ne_of_mem_erase hc
  have hc' := Finset.mem_of_mem_erase hc
  have hca := Finset.ne_of_mem_erase hc'
  have hcf := Finset.mem_of_mem_erase hc'
  have heq : ({c, a, b} : Finset α) = f := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    · rw [h3, Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab]
  exact h.no_two_leaves (heq ▸ hf) hca hcb hab hda hdb

/-- **The local deletion lemma**: a minimal counterexample has no local picture with a
favorable local check. -/
theorem no_local (h : MinCex E) (Q X₀ : Finset (Fin n))
    (hc : LocalCheck P.L P.out P.pos Q X₀) : False := by
  obtain ⟨hX₀, hne, hQ, hQc, hineq⟩ := hc
  set X := X₀.image P.φ with hXdef
  have hdisX : ∀ s : Finset (Fin n), Disjoint (s.image P.φ) X ↔ Disjoint s X₀ := fun s =>
    P.disjoint_image_iff
  set Limg := P.L.image (fun e => e.image P.φ) with hLimg
  have himg_inj : Function.Injective (fun e : Finset (Fin n) => e.image P.φ) :=
    Finset.image_injective P.inj
  have hnotL : ∀ f, (∀ e ∈ P.L, f ≠ e.image P.φ) → f ∉ Limg := fun f hf hfL => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hfL; exact hf e he rfl
  -- outside hit edges and their surviving vertices
  set OH := (hit E X).filter (fun f => f ∉ Limg) with hOH
  set NO := OH.biUnion (fun f => f \ X) with hNO
  have hNOc : NO.card ≤ 2 * OH.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨hfE, hfX⟩ := mem_hit.1 (Finset.mem_filter.1 hf).1
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.1 hfX
    have h3 := h.L.card3 f hfE
    have : f \ X ⊆ f.erase u := fun w hw =>
      Finset.mem_erase.2 ⟨fun hwu => (Finset.mem_sdiff.1 hw).2 (hwu ▸ hu2), (Finset.mem_sdiff.1 hw).1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hu1, h3] at this
    omega
  -- `Q` gives `|Q|` distinct outside hit edges
  have hQOH : Q.card ≤ OH.card := by
    choose! o ho using P.hpos
    refine Finset.card_le_card_of_injOn o (fun i hi => ?_) ?_
    · have hiX : i ∈ X₀ := (Finset.mem_inter.1 (hQ hi)).1
      have hip : i ∈ P.pos := (Finset.mem_inter.1 (hQ hi)).2
      obtain ⟨hoE, hoL, hio⟩ := ho i hip
      exact Finset.mem_filter.2 ⟨mem_hit.2 ⟨hoE, Finset.not_disjoint_iff.2
        ⟨P.φ i, hio, Finset.mem_image_of_mem _ hiX⟩⟩, hnotL _ hoL⟩
    · intro i hi j hj hij
      by_contra hne'
      obtain ⟨e, heL, hie, hje⟩ := hQc i hi j hj hne'
      obtain ⟨hoE, hoL, hio⟩ := ho i (Finset.mem_inter.1 (hQ hi)).2
      obtain ⟨-, -, hjo⟩ := ho j (Finset.mem_inter.1 (hQ hj)).2
      have hjo' : P.φ j ∈ o i := hij ▸ hjo
      have hlin := h.L.linear (o i) hoE (e.image P.φ) (P.hL e heL) (hoL e heL)
      have hsub : ({P.φ i, P.φ j} : Finset α) ⊆ o i ∩ e.image P.φ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.2 ⟨hio, Finset.mem_image_of_mem _ hie⟩
        · exact Finset.mem_inter.2 ⟨hjo', Finset.mem_image_of_mem _ hje⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h' => hne' (P.inj h'))] at this
      omega
  -- isolated edges: each has two vertices in `S`
  set S := (riskL P.L P.out X₀).image P.φ ∪ NO with hS
  have hiso : 2 * hE (del E X) ≤ S.card := by
    refine mul_hE_le S 2 fun f hf => ?_
    have hfd := isoEdges_subset _ hf
    have hfE := del_subset _ _ hfd
    have hfX := (mem_del.1 hfd).2
    -- a vertex of `f` outside `N(X)` has degree 1
    have hdeg1 : ∀ w ∈ f, w ∉ nbr E X → deg E w = 1 := by
      intro w hwf hwn
      unfold deg
      rw [Finset.card_eq_one]
      refine ⟨f, Finset.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
      · obtain ⟨hgE, hwg⟩ := Finset.mem_filter.1 hg
        rw [Finset.mem_singleton]
        by_contra hgf
        by_cases hgX : Disjoint g X
        · exact Finset.disjoint_left.1 ((Finset.mem_filter.1 hf).2 g (mem_del.2 ⟨hgE, hgX⟩) hgf)
            hwf hwg
        · exact hwn (Finset.mem_sdiff.2 ⟨mem_verts.2 ⟨g, mem_hit.2 ⟨hgE, hgX⟩, hwg⟩,
            fun hwX => Finset.disjoint_left.1 hfX hwf hwX⟩)
      · rw [Finset.mem_singleton] at hg; subst hg; exact Finset.mem_filter.2 ⟨hfE, hwf⟩
    have h1 : (f.filter (fun w => ¬ (w ∈ nbr E X))).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.1 ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
      exact h.no_two_leaves' hfE hab ha1 hb1 (hdeg1 a ha1 ha2) (hdeg1 b hb1 hb2)
    have h2 := Finset.card_filter_add_card_filter_not (s := f) (p := fun w => w ∈ nbr E X)
    rw [h.L.card3 f hfE] at h2
    refine le_trans (b := (f.filter (fun w => w ∈ nbr E X)).card) (by omega)
      (Finset.card_le_card (fun u hu => ?_))
    obtain ⟨huf, hun⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_inter.2 ⟨huf, ?_⟩
    rw [nbr, Finset.mem_sdiff] at hun
    obtain ⟨hu1, huX⟩ := hun
    obtain ⟨g, hg, hug⟩ := mem_verts.1 hu1
    by_cases hgL : g ∈ Limg
    · obtain ⟨e, heL, rfl⟩ := Finset.mem_image.1 hgL
      obtain ⟨i, hie, rfl⟩ := Finset.mem_image.1 hug
      have hiX : i ∉ X₀ := fun h' => huX (Finset.mem_image_of_mem _ h')
      have heX : ¬ Disjoint e X₀ := fun hd => (mem_hit.1 hg).2 ((hdisX e).2 hd)
      refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiX⟩, ⟨e, heL, hie, heX⟩, ?_⟩
      by_cases hfL : f ∈ Limg
      · -- `f` is a local isolated edge
        left
        obtain ⟨e', he'L, rfl⟩ := Finset.mem_image.1 hfL
        have he'X : Disjoint e' X₀ := (hdisX e').1 hfX
        refine ⟨e', Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨he'L, he'X⟩, fun e'' he'' hne'' => ?_⟩,
          (P.mem_image_iff).1 huf⟩
        obtain ⟨he''L, he''X⟩ := Finset.mem_filter.1 he''
        have he''d : e''.image P.φ ∈ del E X := mem_del.2 ⟨P.hL e'' he''L, (hdisX e'').2 he''X⟩
        have := (Finset.mem_filter.1 hf).2 _ he''d (fun h' => hne'' (himg_inj h'))
        exact (P.disjoint_image_iff).1 this
      · right
        refine ⟨P.hout f hfE (fun e' he' h' => hfL (h' ▸ Finset.mem_image_of_mem _ he')) i huf, ?_⟩
        intro e' he'L hie' hdis
        have he'd : e'.image P.φ ∈ del E X := mem_del.2 ⟨P.hL e' he'L, (hdisX e').2 hdis⟩
        have hne' : e'.image P.φ ≠ f := fun h' => hfL (h' ▸ Finset.mem_image_of_mem _ he'L)
        exact Finset.disjoint_left.1 ((Finset.mem_filter.1 hf).2 _ he'd hne') huf
          (Finset.mem_image_of_mem _ hie')
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2 ⟨hg, hgL⟩,
        Finset.mem_sdiff.2 ⟨hug, huX⟩⟩)
  have hSc : S.card ≤ (riskL P.L P.out X₀).card + 2 * OH.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le hNOc)
  -- vanishing vertices
  set R := (X₀ ∪ goneL P.L P.out X₀).image P.φ with hR
  have hRc : R.card = X₀.card + (goneL P.L P.out X₀).card := by
    rw [hR, Finset.card_image_of_injective _ P.inj, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi').1).2 hi
  have hRV : R ⊆ verts E := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨e, heL, hie⟩ : ∃ e ∈ P.L, i ∈ e := by
      rcases Finset.mem_union.1 hi with hi | hi
      · exact hX₀ i hi
      · exact (Finset.mem_filter.1 hi).2.2.1
    exact subset_verts (P.hL e heL) (Finset.mem_image_of_mem _ hie)
  have hRd : Disjoint R (verts (del E X)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.disjoint_left.1 (verts_del_disjoint E X) hu' (Finset.mem_image_of_mem _ hi)
    · obtain ⟨-, hio, -, hall⟩ := Finset.mem_filter.1 hi
      obtain ⟨f, hf, hif⟩ := mem_verts.1 hu'
      have hfE := del_subset _ _ hf
      by_cases hfL : ∃ e ∈ P.L, f = e.image P.φ
      · obtain ⟨e, heL, rfl⟩ := hfL
        exact hall e heL ((P.mem_image_iff).1 hif) ((hdisX e).1 (mem_del.1 hf).2)
      · push Not at hfL
        exact hio (P.hout f hfE hfL i hif)
  -- hit edges
  have hD : (hitL P.L X₀).card + OH.card ≤ (hit E X).card := by
    rw [← Finset.card_filter_add_card_filter_not (s := hit E X) (p := fun f => f ∈ Limg)]
    refine Nat.add_le_add_right ?_ _
    rw [← Finset.card_image_of_injective _ himg_inj]
    refine Finset.card_le_card fun f hf => ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨heL, heX⟩ := Finset.mem_filter.1 he
    exact Finset.mem_filter.2 ⟨mem_hit.2 ⟨P.hL e heL, fun hd => heX ((hdisX e).1 hd)⟩,
      Finset.mem_image_of_mem _ heL⟩
  have hDne : (hit E X).Nonempty := by
    obtain ⟨e, he⟩ := hne
    obtain ⟨heL, heX⟩ := Finset.mem_filter.1 he
    exact ⟨_, mem_hit.2 ⟨P.hL e heL, fun hd => heX ((hdisX e).1 hd)⟩⟩
  have hXc : X.card = X₀.card := Finset.card_image_of_injective _ P.inj
  refine h.no_fav_del (X := X) (R := R) (D := hit E X) (hE (del E X)) hRV hRd subset_rfl hDne
    le_rfl ?_
  rw [hRc, hXc]
  omega

end LocPic

end OpenProblemsLab.HYK
