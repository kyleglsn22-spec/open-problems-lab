import Lab.HenningYeoK.LocalDel

/-!
# Local deletions with three known outside edges, leafless case

As `LocalDel`, but three outside edges `o 0, o 1, o 2` are known through their exact traces
`s j` on the labels, and the hypergraph has no vertex of degree 1. Then every vertex of an
isolated edge of `H − X` lost an incidence, so `3 h` is at most the number of such vertices:
labels at risk, surviving labels of hit known edges, unlabelled vertices of hit known edges
(`3 − |s j|` each), and at most two vertices per other outside hit edge. No strict slack is
needed: a leafless minimal counterexample is not `Good`.
-/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

section LocalW

variable {n : ℕ}

/-- Hit known edges. -/
def hitW (s : Fin 3 → Finset (Fin n)) (X₀ : Finset (Fin n)) : Finset (Fin 3) :=
  Finset.univ.filter (fun j => ¬ Disjoint (s j) X₀)

/-- Labels on surviving known edges. -/
def survWv (s : Fin 3 → Finset (Fin n)) (X₀ : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ.filter (fun j => Disjoint (s j) X₀)).biUnion s

/-- Labels that disappear: off `X₀`, not in `out`, on some known edge, all of them hit. -/
def goneW (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n)) (out X₀ : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ \ X₀).filter (fun i => i ∉ out ∧ ((∃ e ∈ L, i ∈ e) ∨ ∃ j, i ∈ s j) ∧
    (∀ e ∈ L, i ∈ e → ¬ Disjoint e X₀) ∧ ∀ j, i ∈ s j → ¬ Disjoint (s j) X₀)

/-- Surviving local edges that may be isolated. -/
def isoW (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n)) (X₀ : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (survL L X₀).filter (fun e => (∀ e' ∈ survL L X₀, e' ≠ e → Disjoint e e') ∧
    Disjoint e (survWv s X₀))

/-- Labels on a hit local edge that may lie on an isolated edge of `H − X`. -/
def riskW (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n)) (out X₀ : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ \ X₀).filter (fun i => (∃ e ∈ L, i ∈ e ∧ ¬ Disjoint e X₀) ∧
    ((∃ e ∈ isoW L s X₀, i ∈ e) ∨
      ((i ∈ out ∨ i ∈ survWv s X₀) ∧ ∀ e ∈ L, i ∈ e → ¬ Disjoint e X₀)))

/-- Surviving labels of hit known edges. -/
def nbW (s : Fin 3 → Finset (Fin n)) (X₀ : Finset (Fin n)) : Finset (Fin n) :=
  (hitW s X₀).biUnion (fun j => s j \ X₀)

/-- Unlabelled vertices of hit known edges. -/
def uW (s : Fin 3 → Finset (Fin n)) (X₀ : Finset (Fin n)) : ℕ :=
  ∑ j ∈ hitW s X₀, (3 - (s j).card)

/-- Labels pairwise on a common known edge. -/
def CoLocalW (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n)) (Q : Finset (Fin n)) :
    Prop :=
  ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → (∃ e ∈ L, i ∈ e ∧ j ∈ e) ∨ ∃ k, i ∈ s k ∧ j ∈ s k

instance (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n)) (Q : Finset (Fin n)) :
    Decidable (CoLocalW L s Q) := by
  unfold CoLocalW; infer_instance

/-- The leafless local check (tripled). -/
def LocalCheckW (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n))
    (out pos Q X₀ : Finset (Fin n)) : Prop :=
  (∀ i ∈ X₀, (∃ e ∈ L, i ∈ e) ∨ ∃ j, i ∈ s j) ∧
    ((hitL L X₀).Nonempty ∨ (hitW s X₀).Nonempty) ∧ Q ⊆ X₀ ∩ pos ∧ CoLocalW L s Q ∧
    51000 * X₀.card + 983 * ((riskW L s out X₀ ∪ nbW s X₀).card + uW s X₀) ≤
      12027 * (X₀.card + (goneW L s out X₀).card) +
        11970 * ((hitL L X₀).card + (hitW s X₀).card) + 10004 * Q.card

instance (L : Finset (Finset (Fin n))) (s : Fin 3 → Finset (Fin n))
    (out pos Q X₀ : Finset (Fin n)) : Decidable (LocalCheckW L s out pos Q X₀) := by
  unfold LocalCheckW; infer_instance

end LocalW

/-- A local picture with three known outside edges. -/
structure LocPicW (E : Finset (Finset α)) (n : ℕ) where
  φ : Fin n → α
  inj : Function.Injective φ
  L : Finset (Finset (Fin n))
  s : Fin 3 → Finset (Fin n)
  o : Fin 3 → Finset α
  out : Finset (Fin n)
  pos : Finset (Fin n)
  hL : ∀ e ∈ L, e.image φ ∈ E
  ho : ∀ j, o j ∈ E
  hoL : ∀ j, ∀ e ∈ L, o j ≠ e.image φ
  hoinj : Function.Injective o
  hs : ∀ j i, φ i ∈ o j ↔ i ∈ s j
  hout : ∀ f ∈ E, (∀ e ∈ L, f ≠ e.image φ) → (∀ j, f ≠ o j) → ∀ i, φ i ∈ f → i ∈ out
  hpos : ∀ i ∈ pos, ∃ f ∈ E, (∀ e ∈ L, f ≠ e.image φ) ∧ (∀ j, f ≠ o j) ∧ φ i ∈ f

namespace LocPicW

variable {E : Finset (Finset α)} {n : ℕ} (P : LocPicW E n)

lemma mem_image_iff {i : Fin n} {t : Finset (Fin n)} : P.φ i ∈ t.image P.φ ↔ i ∈ t :=
  ⟨fun h => by obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 h; exact P.inj hji ▸ hj,
    Finset.mem_image_of_mem _⟩

lemma disjoint_image_iff {t u : Finset (Fin n)} :
    Disjoint (t.image P.φ) (u.image P.φ) ↔ Disjoint t u := by
  rw [Finset.disjoint_image P.inj]

/-- A known edge meets `X = φ '' X₀` iff its trace meets `X₀`. -/
lemma o_disjoint_iff (X₀ : Finset (Fin n)) (j : Fin 3) :
    Disjoint (P.o j) (X₀.image P.φ) ↔ Disjoint (P.s j) X₀ := by
  constructor
  · intro h; rw [Finset.disjoint_left]; intro i hi hiX
    exact Finset.disjoint_left.1 h ((P.hs j i).2 hi) (Finset.mem_image_of_mem _ hiX)
  · intro h; rw [Finset.disjoint_left]; intro u hu huX
    obtain ⟨i, hiX, rfl⟩ := Finset.mem_image.1 huX
    exact Finset.disjoint_left.1 h ((P.hs j i).1 hu) hiX

/-- **The leafless local deletion lemma.** -/
theorem no_localW (h : MinCex E) (hleaf : ∀ v, deg E v ≠ 1) (Q X₀ : Finset (Fin n))
    (hc : LocalCheckW P.L P.s P.out P.pos Q X₀) : False := by
  obtain ⟨hX₀, hne, hQ, hQc, hineq⟩ := hc
  set X := X₀.image P.φ with hXdef
  have hdisX : ∀ t : Finset (Fin n), Disjoint (t.image P.φ) X ↔ Disjoint t X₀ := fun t =>
    P.disjoint_image_iff
  set Limg := P.L.image (fun e => e.image P.φ) with hLimg
  have himg_inj : Function.Injective (fun e : Finset (Fin n) => e.image P.φ) :=
    Finset.image_injective P.inj
  have hoLimg : ∀ j, P.o j ∉ Limg := fun j hj => by
    obtain ⟨e, he, he'⟩ := Finset.mem_image.1 hj; exact P.hoL j e he he'.symm
  -- other outside hit edges
  set OH := (hit E X).filter (fun f => f ∉ Limg ∧ ∀ j, f ≠ P.o j) with hOH
  set NO := OH.biUnion (fun f => f \ X) with hNO
  have hNOc : NO.card ≤ 2 * OH.card := by
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    obtain ⟨hfE, hfX⟩ := mem_hit.1 (Finset.mem_filter.1 hf).1
    obtain ⟨u, hu1, hu2⟩ := Finset.not_disjoint_iff.1 hfX
    have h3 := h.L.card3 f hfE
    have : f \ X ⊆ f.erase u := fun w hw =>
      Finset.mem_erase.2 ⟨fun hwu => (Finset.mem_sdiff.1 hw).2 (hwu ▸ hu2),
        (Finset.mem_sdiff.1 hw).1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hu1, h3] at this
    omega
  -- unlabelled vertices of hit known edges
  set U := (hitW P.s X₀).biUnion (fun j => P.o j \ (P.s j).image P.φ) with hU
  have hUc : U.card ≤ uW P.s X₀ := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    have hsub : (P.s j).image P.φ ⊆ P.o j := fun u hu => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu; exact (P.hs j i).2 hi
    rw [Finset.card_sdiff_of_subset hsub, h.L.card3 _ (P.ho j),
      Finset.card_image_of_injective _ P.inj]
  -- `Q` gives `|Q|` distinct other outside hit edges
  have hQOH : Q.card ≤ OH.card := by
    choose! o' ho' using P.hpos
    refine Finset.card_le_card_of_injOn o' (fun i hi => ?_) ?_
    · have hiX : i ∈ X₀ := (Finset.mem_inter.1 (hQ hi)).1
      have hip : i ∈ P.pos := (Finset.mem_inter.1 (hQ hi)).2
      obtain ⟨hoE, hoL', hoo, hio⟩ := ho' i hip
      refine Finset.mem_filter.2 ⟨mem_hit.2 ⟨hoE, Finset.not_disjoint_iff.2
        ⟨P.φ i, hio, Finset.mem_image_of_mem _ hiX⟩⟩, fun hm => ?_, hoo⟩
      obtain ⟨e, he, he'⟩ := Finset.mem_image.1 hm; exact hoL' e he he'.symm
    · intro i hi j hj hij
      by_contra hne'
      obtain ⟨hoE, hoL', hoo, hio⟩ := ho' i (Finset.mem_inter.1 (hQ hi)).2
      obtain ⟨-, -, -, hjo⟩ := ho' j (Finset.mem_inter.1 (hQ hj)).2
      have hjo' : P.φ j ∈ o' i := hij ▸ hjo
      have hij' : P.φ i ≠ P.φ j := fun h' => hne' (P.inj h')
      -- a common known edge `g` meets `o' i` in two points
      have key : ∀ g ∈ E, o' i ≠ g → P.φ i ∈ g → P.φ j ∈ g → False := fun g hg hne'' hig hjg => by
        have hlin := h.L.linear (o' i) hoE g hg hne''
        have hsub : ({P.φ i, P.φ j} : Finset α) ⊆ o' i ∩ g := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.2 ⟨hio, hig⟩
          · exact Finset.mem_inter.2 ⟨hjo', hjg⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hij'] at this
        omega
      rcases hQc i hi j hj hne' with ⟨e, heL, hie, hje⟩ | ⟨k, hik, hjk⟩
      · exact key _ (P.hL e heL) (hoL' e heL) (Finset.mem_image_of_mem _ hie)
          (Finset.mem_image_of_mem _ hje)
      · exact key _ (P.ho k) (hoo k) ((P.hs k i).2 hik) ((P.hs k j).2 hjk)
  -- isolated edges: all three vertices in `S`
  set S := ((riskW P.L P.s P.out X₀ ∪ nbW P.s X₀).image P.φ ∪ U) ∪ NO with hS
  have hiso : 3 * hE (del E X) ≤ S.card := by
    refine mul_hE_le S 3 fun f hf => ?_
    have hfd := isoEdges_subset _ hf
    have hfE := del_subset _ _ hfd
    have hfX := (mem_del.1 hfd).2
    have hisol : ∀ g ∈ del E X, g ≠ f → Disjoint f g := (Finset.mem_filter.1 hf).2
    -- every vertex of `f` is in `N(X)`
    have hnbr : ∀ w ∈ f, w ∈ nbr E X := by
      intro w hwf
      by_contra hwn
      apply hleaf w
      unfold deg
      rw [Finset.card_eq_one]
      refine ⟨f, Finset.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
      · obtain ⟨hgE, hwg⟩ := Finset.mem_filter.1 hg
        rw [Finset.mem_singleton]
        by_contra hgf
        by_cases hgX : Disjoint g X
        · exact Finset.disjoint_left.1 (hisol g (mem_del.2 ⟨hgE, hgX⟩) hgf) hwf hwg
        · exact hwn (Finset.mem_sdiff.2 ⟨mem_verts.2 ⟨g, mem_hit.2 ⟨hgE, hgX⟩, hwg⟩,
            fun hwX => Finset.disjoint_left.1 hfX hwf hwX⟩)
      · rw [Finset.mem_singleton] at hg; subst hg; exact Finset.mem_filter.2 ⟨hfE, hwf⟩
    -- a label of `f` lies on no surviving local edge unless `f` is that edge
    have hnosurv : ∀ i, P.φ i ∈ f → f ∉ Limg → ∀ e ∈ P.L, i ∈ e → ¬ Disjoint e X₀ := by
      intro i hif hfL e heL hie hdis
      have hed : e.image P.φ ∈ del E X := mem_del.2 ⟨P.hL e heL, (hdisX e).2 hdis⟩
      have hne' : e.image P.φ ≠ f := fun h' => hfL (h' ▸ Finset.mem_image_of_mem _ heL)
      exact Finset.disjoint_left.1 (hisol _ hed hne') hif (Finset.mem_image_of_mem _ hie)
    have hsubS : f ⊆ S := by
      intro u huf
      have hun := hnbr u huf
      rw [nbr, Finset.mem_sdiff] at hun
      obtain ⟨hu1, huX⟩ := hun
      obtain ⟨g, hg, hug⟩ := mem_verts.1 hu1
      by_cases hgL : g ∈ Limg
      · obtain ⟨e, heL, rfl⟩ := Finset.mem_image.1 hgL
        obtain ⟨i, hie, rfl⟩ := Finset.mem_image.1 hug
        have hiX : i ∉ X₀ := fun h' => huX (Finset.mem_image_of_mem _ h')
        have heX : ¬ Disjoint e X₀ := fun hd => (mem_hit.1 hg).2 ((hdisX e).2 hd)
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_union_left _ ?_)))
        refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiX⟩,
          ⟨e, heL, hie, heX⟩, ?_⟩
        by_cases hfL : f ∈ Limg
        · -- `f` is a local isolated edge
          left
          obtain ⟨e', he'L, rfl⟩ := Finset.mem_image.1 hfL
          have he'X : Disjoint e' X₀ := (hdisX e').1 hfX
          refine ⟨e', Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨he'L, he'X⟩,
            fun e'' he'' hne'' => ?_, ?_⟩, (P.mem_image_iff).1 huf⟩
          · obtain ⟨he''L, he''X⟩ := Finset.mem_filter.1 he''
            have he''d : e''.image P.φ ∈ del E X :=
              mem_del.2 ⟨P.hL e'' he''L, (hdisX e'').2 he''X⟩
            have := hisol _ he''d (fun h' => hne'' (himg_inj h'))
            exact (P.disjoint_image_iff).1 this
          · rw [Finset.disjoint_left]
            intro i' hi'e hi'W
            obtain ⟨j, hj, hi'j⟩ := Finset.mem_biUnion.1 hi'W
            have hjs := (Finset.mem_filter.1 hj).2
            have hod : P.o j ∈ del E X := mem_del.2 ⟨P.ho j, (P.o_disjoint_iff X₀ j).2 hjs⟩
            have hne' : P.o j ≠ e'.image P.φ := P.hoL j e' he'L
            exact Finset.disjoint_left.1 (hisol _ hod hne') (Finset.mem_image_of_mem _ hi'e)
              ((P.hs j i').2 hi'j)
        · right
          refine ⟨?_, hnosurv i huf hfL⟩
          by_cases hfo : ∃ j, f = P.o j
          · obtain ⟨j, rfl⟩ := hfo
            right
            refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              (P.o_disjoint_iff X₀ j).1 hfX⟩, (P.hs j i).1 huf⟩
          · push Not at hfo
            left
            exact P.hout f hfE (fun e' he' h' => hfL (h' ▸ Finset.mem_image_of_mem _ he')) hfo i huf
      · by_cases hgo : ∃ j, g = P.o j
        · obtain ⟨j, rfl⟩ := hgo
          have hjh : j ∈ hitW P.s X₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun hd => (mem_hit.1 hg).2 ((P.o_disjoint_iff X₀ j).2 hd)⟩
          by_cases hur : u ∈ (P.s j).image P.φ
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hur
            have hiX : i ∉ X₀ := fun h' => huX (Finset.mem_image_of_mem _ h')
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
              (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, hjh,
                Finset.mem_sdiff.2 ⟨hi, hiX⟩⟩))))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨j, hjh, Finset.mem_sdiff.2 ⟨hug, hur⟩⟩))
        · push Not at hgo
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, Finset.mem_filter.2
            ⟨hg, hgL, hgo⟩, Finset.mem_sdiff.2 ⟨hug, huX⟩⟩)
    rw [Finset.inter_eq_left.2 hsubS, h.L.card3 f hfE]
  have hSc : S.card ≤ (riskW P.L P.s P.out X₀ ∪ nbW P.s X₀).card + uW P.s X₀ + 2 * OH.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have := (Finset.card_union_le ((riskW P.L P.s P.out X₀ ∪ nbW P.s X₀).image P.φ) U).trans
      (Nat.add_le_add Finset.card_image_le hUc)
    omega
  -- vanishing vertices
  set R := (X₀ ∪ goneW P.L P.s P.out X₀).image P.φ with hR
  have hRc : R.card = X₀.card + (goneW P.L P.s P.out X₀).card := by
    rw [hR, Finset.card_image_of_injective _ P.inj, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hi').1).2 hi
  have hRV : R ⊆ verts E := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    have hk : (∃ e ∈ P.L, i ∈ e) ∨ ∃ j, i ∈ P.s j := by
      rcases Finset.mem_union.1 hi with hi | hi
      · exact hX₀ i hi
      · exact (Finset.mem_filter.1 hi).2.2.1
    rcases hk with ⟨e, heL, hie⟩ | ⟨j, hij⟩
    · exact subset_verts (P.hL e heL) (Finset.mem_image_of_mem _ hie)
    · exact subset_verts (P.ho j) ((P.hs j i).2 hij)
  have hRd : Disjoint R (verts (del E X)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
    rcases Finset.mem_union.1 hi with hi | hi
    · exact Finset.disjoint_left.1 (verts_del_disjoint E X) hu' (Finset.mem_image_of_mem _ hi)
    · obtain ⟨-, hio, -, hallL, hallW⟩ := Finset.mem_filter.1 hi
      obtain ⟨f, hf, hif⟩ := mem_verts.1 hu'
      have hfE := del_subset _ _ hf
      by_cases hfL : ∃ e ∈ P.L, f = e.image P.φ
      · obtain ⟨e, heL, rfl⟩ := hfL
        exact hallL e heL ((P.mem_image_iff).1 hif) ((hdisX e).1 (mem_del.1 hf).2)
      · push Not at hfL
        by_cases hfo : ∃ j, f = P.o j
        · obtain ⟨j, rfl⟩ := hfo
          exact hallW j ((P.hs j i).1 hif) ((P.o_disjoint_iff X₀ j).1 (mem_del.1 hf).2)
        · push Not at hfo
          exact hio (P.hout f hfE hfL hfo i hif)
  -- hit edges
  have hD : (hitL P.L X₀).card + (hitW P.s X₀).card + OH.card ≤ (hit E X).card := by
    set A := (hitL P.L X₀).image (fun e => e.image P.φ) with hA
    set B := (hitW P.s X₀).image P.o with hB
    have hAc : A.card = (hitL P.L X₀).card := Finset.card_image_of_injective _ himg_inj
    have hBc : B.card = (hitW P.s X₀).card := Finset.card_image_of_injective _ P.hoinj
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro f hfA hfB
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hfA
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hfB
      exact P.hoL j e (Finset.mem_filter.1 he).1 hj
    have hABO : Disjoint (A ∪ B) OH := by
      rw [Finset.disjoint_left]; intro f hf hfO
      obtain ⟨-, hfL, hfo⟩ := Finset.mem_filter.1 hfO
      rcases Finset.mem_union.1 hf with hfA | hfB
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hfA
        exact hfL (Finset.mem_image_of_mem _ (Finset.mem_filter.1 he).1)
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hfB; exact hfo j rfl
    have hsub : (A ∪ B) ∪ OH ⊆ hit E X := by
      refine Finset.union_subset (Finset.union_subset ?_ ?_) (Finset.filter_subset _ _)
      · intro f hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨heL, heX⟩ := Finset.mem_filter.1 he
        exact mem_hit.2 ⟨P.hL e heL, fun hd => heX ((hdisX e).1 hd)⟩
      · intro f hf
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hf
        exact mem_hit.2 ⟨P.ho j, fun hd => (Finset.mem_filter.1 hj).2
          ((P.o_disjoint_iff X₀ j).1 hd)⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hABO, Finset.card_union_of_disjoint hAB, hAc, hBc] at this
    exact this
  have hDne : (hit E X).Nonempty := by
    rcases hne with ⟨e, he⟩ | ⟨j, hj⟩
    · obtain ⟨heL, heX⟩ := Finset.mem_filter.1 he
      exact ⟨_, mem_hit.2 ⟨P.hL e heL, fun hd => heX ((hdisX e).1 hd)⟩⟩
    · exact ⟨_, mem_hit.2 ⟨P.ho j, fun hd => (Finset.mem_filter.1 hj).2
        ((P.o_disjoint_iff X₀ j).1 hd)⟩⟩
  have hXc : X.card = X₀.card := Finset.card_image_of_injective _ P.inj
  have hgood := h.good_del (X := X) (R := R) (D := hit E X) (hE (del E X)) hRV hRd subset_rfl
    hDne le_rfl (by rw [hRc, hXc]; omega)
  exact h.bad ⟨hgood, fun ⟨v, hv⟩ => absurd hv (hleaf v)⟩

end LocPicW

end OpenProblemsLab.HYK
