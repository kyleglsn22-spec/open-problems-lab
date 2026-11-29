import Lab.Erdos757.EightN
import Lab.Erdos757.UpperBound
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Erdős #757: the exact values `f(20) = 12` and `f(22) = 13`

`f(n)` is the smallest possible size of a largest Sidon subset of an `n`-point `(4,5)`-set.
`IsF n k` below says `f(n) = k`: every `n`-point `(4,5)`-set of reals has a Sidon subset of
size `k`, and some `n`-point `(4,5)`-set of reals has no Sidon subset larger than `k`.

* Lower bounds: `17τ ≤ 8n − 8` (`EightN.exists_sidon_eightN`, from Henning–Yeo Theorem 6).
* Upper bounds: separated unions. If `A` and `B` are `(4,5)`-sets of integers, every
  difference of `B` against `A` is larger than every internal difference, and `A`, `B` share
  no nonzero difference, then `A ∪ B` is a `(4,5)`-set (`union45`, via Cauchy–Davenport),
  and its Sidon subsets have at most `f_A + f_B` points (`sidonLe_union`).
  - `n = 22`: the 12-point set `OpenProblemsLab.E757.A₀` (largest Sidon subset 7) together with a
    dilated copy `D₁ = 3000 + 6·D₀` of a 10-point subset `D₀` of it (largest Sidon subset 6).
  - `n = 20`: `D₀ ∪ D₁`.
-/

open scoped Pointwise

namespace OpenProblemsLab.E757.ExactValues

open OpenProblemsLab.E757.LowerBound

/- ## Separated unions of integer `(4,5)`-sets -/

/-- The `(4,5)` condition for a finset of integers. -/
def Is45Z (A : Finset ℤ) : Prop := ∀ B ∈ A.powersetCard 4, 11 ≤ (B - B).card

/-- Every Sidon subset of `A` has at most `k` points. -/
def SidonLe (A : Finset ℤ) (k : ℕ) : Prop := ∀ S ⊆ A, IsSidon (S : Set ℤ) → S.card ≤ k

/-- Cauchy–Davenport for differences in `ℤ`. -/
lemma card_sub_ge {s t : Finset ℤ} (hs : s.Nonempty) (ht : t.Nonempty) :
    s.card + t.card - 1 ≤ (s - t).card := by
  rw [sub_eq_add_neg]
  have := cauchy_davenport_add_of_linearOrder_isCancelAdd hs ht.neg
  rwa [Finset.card_neg] at this

lemma Is45Z.mono {A B : Finset ℤ} (h : Is45Z A) (hBA : B ⊆ A) : Is45Z B :=
  fun Q hQ => h Q (Finset.powersetCard_mono hBA hQ)

/-- **Separated unions.** -/
theorem union45 {A B : Finset ℤ} {W : ℤ} (hA : Is45Z A) (hB : Is45Z B)
    (hWA : ∀ x ∈ A, ∀ y ∈ A, x - y ≤ W) (hWB : ∀ x ∈ B, ∀ y ∈ B, x - y ≤ W)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, W < b - a)
    (hdiff : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, a - a' = b - b' → a = a') :
    Is45Z (A ∪ B) := by
  intro Q hQ
  obtain ⟨hQs, hQc⟩ := Finset.mem_powersetCard.1 hQ
  set QA := Q.filter (· ∈ A) with hQA
  set QB := Q.filter (· ∈ B) with hQB
  have hQAs : QA ⊆ Q := Finset.filter_subset _ _
  have hQBs : QB ⊆ Q := Finset.filter_subset _ _
  have hQAA : QA ⊆ A := fun x hx => (Finset.mem_filter.1 hx).2
  have hQBB : QB ⊆ B := fun x hx => (Finset.mem_filter.1 hx).2
  have hsplit : QA.card + QB.card = 4 := by
    rw [← hQc, ← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [hQA, hQB, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hx
        rcases Finset.mem_union.1 (hQs hx) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      have h1 := hcross x (hQAA hxA) x (hQBB hxB)
      have h2 := hWA x (hQAA hxA) x (hQAA hxA)
      omega
  rcases QA.eq_empty_or_nonempty with hAe | hAne
  · have : QB = Q := Finset.eq_of_subset_of_card_le hQBs (by rw [hAe] at hsplit; simp at hsplit; omega)
    exact hB Q (Finset.mem_powersetCard.2 ⟨this ▸ hQBB, hQc⟩)
  rcases QB.eq_empty_or_nonempty with hBe | hBne
  · have : QA = Q := Finset.eq_of_subset_of_card_le hQAs (by rw [hBe] at hsplit; simp at hsplit; omega)
    exact hA Q (Finset.mem_powersetCard.2 ⟨this ▸ hQAA, hQc⟩)
  -- both parts nonempty
  set IA := QA - QA
  set IB := QB - QB
  set X := QB - QA
  set Y := QA - QB
  have hIA : QA.card + QA.card - 1 ≤ IA.card := card_sub_ge hAne hAne
  have hIB : QB.card + QB.card - 1 ≤ IB.card := card_sub_ge hBne hBne
  have hX : QB.card + QA.card - 1 ≤ X.card := card_sub_ge hBne hAne
  have hY : QA.card + QB.card - 1 ≤ Y.card := card_sub_ge hAne hBne
  have hinter : (IA ∩ IB).card ≤ 1 := by
    refine (Finset.card_le_card (t := {0}) ?_).trans (by simp)
    intro x hx
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.1 hx
    obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_sub.1 hxA
    obtain ⟨b, hb, b', hb', hbb⟩ := Finset.mem_sub.1 hxB
    have := hdiff a (hQAA ha) a' (hQAA ha') b (hQBB hb) b' (hQBB hb') hbb.symm
    simp [this]
  have hI := Finset.card_union_add_card_inter IA IB
  -- location of the three pieces
  have hIloc : ∀ x ∈ IA ∪ IB, -W ≤ x ∧ x ≤ W := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_sub.1 hx
      have := hWA a (hQAA ha) a' (hQAA ha'); have := hWA a' (hQAA ha') a (hQAA ha); omega
    · obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_sub.1 hx
      have := hWB a (hQBB ha) a' (hQBB ha'); have := hWB a' (hQBB ha') a (hQBB ha); omega
  have hXloc : ∀ x ∈ X, W < x := by
    intro x hx
    obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_sub.1 hx
    exact hcross a (hQAA ha) b (hQBB hb)
  have hYloc : ∀ x ∈ Y, x < -W := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hx
    have := hcross a (hQAA ha) b (hQBB hb); omega
  have hW0 : 0 ≤ W := by
    obtain ⟨a, ha⟩ := hAne
    have := hWA a (hQAA ha) a (hQAA ha); omega
  have d1 : Disjoint (IA ∪ IB) X := Finset.disjoint_left.2 fun x h1 h2 => by
    have := hIloc x h1; have := hXloc x h2; omega
  have d2 : Disjoint (IA ∪ IB ∪ X) Y := Finset.disjoint_left.2 fun x h1 h2 => by
    have := hYloc x h2
    rcases Finset.mem_union.1 h1 with h1 | h1
    · have := hIloc x h1; omega
    · have := hXloc x h1; omega
  have hsub : IA ∪ IB ∪ X ∪ Y ⊆ Q - Q :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.sub_subset_sub hQAs hQAs) (Finset.sub_subset_sub hQBs hQBs))
      (Finset.sub_subset_sub hQBs hQAs)) (Finset.sub_subset_sub hQAs hQBs)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1] at hcard
  have hAc := hAne.card_pos
  have hBc := hBne.card_pos
  omega

/-- Sidon bounds add up over a union. -/
theorem sidonLe_union {A B : Finset ℤ} {k l : ℕ} (hA : SidonLe A k) (hB : SidonLe B l) :
    SidonLe (A ∪ B) (k + l) := by
  intro S hS hSid
  have mono : ∀ T ⊆ S, IsSidon (T : Set ℤ) := fun T hT i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ hs =>
    hSid i₁ (hT h₁) j₁ (hT h₂) i₂ (hT h₃) j₂ (hT h₄) hs
  have h1 := hA (S.filter (· ∈ A)) (fun x hx => (Finset.mem_filter.1 hx).2)
    (mono _ (Finset.filter_subset _ _))
  have h2 := hB (S.filter (· ∈ B)) (fun x hx => (Finset.mem_filter.1 hx).2)
    (mono _ (Finset.filter_subset _ _))
  have hcov : S ⊆ S.filter (· ∈ A) ∪ S.filter (· ∈ B) := by
    intro x hx
    rcases Finset.mem_union.1 (hS hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

/-- A Sidon bound from a list of progressions hitting every `(k+1)`-subset. -/
theorem sidonLe_of_hit {A : Finset ℤ} {k : ℕ} (AP : List (ℤ × ℤ × ℤ))
    (hAP : ∀ t ∈ AP, t.1 + t.2.1 = t.2.2 + t.2.2 ∧ t.1 < t.2.2)
    (hhit : ∀ B ∈ A.powersetCard (k + 1), ∃ t ∈ AP, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B) :
    SidonLe A k := by
  intro S hS hSid
  by_contra hlt
  push Not at hlt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ S.card by omega)
  obtain ⟨⟨a, b, c⟩, ht, ha, hb, hc⟩ :=
    hhit T (Finset.mem_powersetCard.2 ⟨hTS.trans hS, hTcard⟩)
  obtain ⟨hsum, hlt'⟩ := hAP _ ht
  rcases hSid a (hTS ha) c (hTS hc) b (hTS hb) c (hTS hc) hsum with ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp at hlt' <;> omega

/- ## Transfer to the reals -/

/-- The cast `ℤ → ℝ` as an additive monoid hom. -/
abbrev ι : ℤ →+ ℝ := Int.castAddHom ℝ

lemma ι_injective : Function.Injective ι := Int.cast_injective

lemma exists_preimage {A₀ : Finset ℤ} {B : Set ℝ} (hB : B ⊆ ι '' (A₀ : Set ℤ)) :
    ∃ B₀ : Finset ℤ, B₀ ⊆ A₀ ∧ B = ι '' (B₀ : Set ℤ) := by
  classical
  refine ⟨A₀.filter (fun z => ι z ∈ B), Finset.filter_subset _ _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := hB hx
    exact ⟨z, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hz, hx⟩), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hz)).2

/-- An integer `(4,5)`-set with Sidon bound `k` gives a real one of the same size. -/
theorem real_witness {A₀ : Finset ℤ} {k : ℕ} (h45 : Is45Z A₀) (hS : SidonLe A₀ k) :
    ∃ A : Set ℝ, A.Finite ∧ A.ncard = A₀.card ∧ Is45 A ∧
      ∀ S ⊆ A, IsSidon S → S.ncard ≤ k := by
  refine ⟨ι '' (A₀ : Set ℤ), (A₀.finite_toSet).image _, ?_, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ ι_injective, Set.ncard_coe_finset]
  · intro B hB hcard
    obtain ⟨B₀, hB₀, rfl⟩ := exists_preimage hB
    rw [Set.ncard_image_of_injective _ ι_injective, Set.ncard_coe_finset] at hcard
    have key := h45 B₀ (Finset.mem_powersetCard.2 ⟨hB₀, hcard⟩)
    rw [← Set.image_sub, Set.ncard_image_of_injective _ ι_injective, ← Finset.coe_sub,
      Set.ncard_coe_finset]
    exact key
  · intro S hSA hSid
    obtain ⟨S₀, hS₀, rfl⟩ := exists_preimage hSA
    rw [Set.ncard_image_of_injective _ ι_injective, Set.ncard_coe_finset]
    refine hS S₀ hS₀ ?_
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    have := hSid (ι i₁) ⟨i₁, hi₁, rfl⟩ (ι j₁) ⟨j₁, hj₁, rfl⟩ (ι i₂) ⟨i₂, hi₂, rfl⟩
      (ι j₂) ⟨j₂, hj₂, rfl⟩ (by rw [← map_add, ← map_add, hsum])
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨ι_injective h1, ι_injective h2⟩
    · exact Or.inr ⟨ι_injective h1, ι_injective h2⟩

/- ## The blocks -/

/-- The 12-point set of `UpperBound.lean` (largest Sidon subset: 7 points). -/
abbrev U : Finset ℤ := OpenProblemsLab.E757.A₀

lemma U_45 : Is45Z U := OpenProblemsLab.E757.A₀_45

lemma U_sidon : SidonLe U 7 :=
  fun S hS hSid => by
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 8 ≤ S.card by omega)
    exact OpenProblemsLab.E757.A₀_no_sidon8 T (Finset.mem_powersetCard.2 ⟨hTS.trans hS, hTcard⟩)
      (fun i₁ h₁ j₁ h₂ i₂ h₃ j₂ h₄ => hSid i₁ (hTS h₁) j₁ (hTS h₂) i₂ (hTS h₃) j₂ (hTS h₄))

/-- A 10-point subset of `U` (largest Sidon subset: 6 points). -/
def D₀ : Finset ℤ := {0, 92, 95, 107, 119, 184, 190, 238, 261, 384}

/-- The copy `3000 + 6 · D₀`. -/
def D₁ : Finset ℤ := {3000, 3552, 3570, 3642, 3714, 4104, 4140, 4428, 4566, 5304}

lemma D₀_sub : D₀ ⊆ U := by decide +kernel

lemma D₀_45 : Is45Z D₀ := U_45.mono D₀_sub

lemma D₁_45 : Is45Z D₁ := by unfold Is45Z; decide +kernel

def APD₀ : List (ℤ × ℤ × ℤ) :=
  [(0, 184, 92), (0, 190, 95), (0, 238, 119), (92, 384, 238), (95, 119, 107),
   (107, 261, 184), (119, 261, 190)]

def APD₁ : List (ℤ × ℤ × ℤ) :=
  [(3000, 4104, 3552), (3000, 4140, 3570), (3000, 4428, 3714), (3552, 5304, 4428),
   (3570, 3714, 3642), (3642, 4566, 4104), (3714, 4566, 4140)]

lemma APD₀_spec : ∀ t ∈ APD₀, t.1 + t.2.1 = t.2.2 + t.2.2 ∧ t.1 < t.2.2 := by decide +kernel
lemma APD₁_spec : ∀ t ∈ APD₁, t.1 + t.2.1 = t.2.2 + t.2.2 ∧ t.1 < t.2.2 := by decide +kernel

lemma D₀_hit : ∀ B ∈ D₀.powersetCard 7, ∃ t ∈ APD₀, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B := by
  decide +kernel
lemma D₁_hit : ∀ B ∈ D₁.powersetCard 7, ∃ t ∈ APD₁, t.1 ∈ B ∧ t.2.1 ∈ B ∧ t.2.2 ∈ B := by
  decide +kernel

lemma D₀_sidon : SidonLe D₀ 6 := sidonLe_of_hit APD₀ APD₀_spec D₀_hit
lemma D₁_sidon : SidonLe D₁ 6 := sidonLe_of_hit APD₁ APD₁_spec D₁_hit

/- ### Separation conditions (`W = 2304 = 6 · 384`) -/

lemma U_W : ∀ x ∈ U, ∀ y ∈ U, x - y ≤ 2304 := by decide +kernel
lemma D₀_W : ∀ x ∈ D₀, ∀ y ∈ D₀, x - y ≤ 2304 := by decide +kernel
lemma D₁_W : ∀ x ∈ D₁, ∀ y ∈ D₁, x - y ≤ 2304 := by decide +kernel
lemma U_D₁_cross : ∀ a ∈ U, ∀ b ∈ D₁, 2304 < b - a := by decide +kernel
lemma D₀_D₁_cross : ∀ a ∈ D₀, ∀ b ∈ D₁, 2304 < b - a := by decide +kernel

/-- `U` and `D₁` share no nonzero difference. -/
lemma U_D₁_diffset : ∀ d ∈ U - U, d ∈ D₁ - D₁ → d = 0 := by decide +kernel

lemma U_D₁_diff : ∀ a ∈ U, ∀ a' ∈ U, ∀ b ∈ D₁, ∀ b' ∈ D₁, a - a' = b - b' → a = a' := by
  intro a ha a' ha' b hb b' hb' h
  have := U_D₁_diffset (a - a') (Finset.sub_mem_sub ha ha') (h ▸ Finset.sub_mem_sub hb hb')
  omega

lemma D₀_D₁_diff : ∀ a ∈ D₀, ∀ a' ∈ D₀, ∀ b ∈ D₁, ∀ b' ∈ D₁, a - a' = b - b' → a = a' :=
  fun a ha a' ha' => U_D₁_diff a (D₀_sub ha) a' (D₀_sub ha')

/- ## The 22- and 20-point sets -/

lemma UD₁_45 : Is45Z (U ∪ D₁) := union45 U_45 D₁_45 U_W D₁_W U_D₁_cross U_D₁_diff
lemma UD₁_sidon : SidonLe (U ∪ D₁) 13 := sidonLe_union U_sidon D₁_sidon
lemma UD₁_card : (U ∪ D₁).card = 22 := by decide +kernel

lemma D₀D₁_45 : Is45Z (D₀ ∪ D₁) := union45 D₀_45 D₁_45 D₀_W D₁_W D₀_D₁_cross D₀_D₁_diff
lemma D₀D₁_sidon : SidonLe (D₀ ∪ D₁) 12 := sidonLe_union D₀_sidon D₁_sidon
lemma D₀D₁_card : (D₀ ∪ D₁).card = 20 := by decide +kernel

/- ## Main results -/

/-- `f(n) = k`: every `n`-point `(4,5)`-set of reals has a Sidon subset with `k` points, and
some `n`-point `(4,5)`-set of reals has no Sidon subset with more than `k` points. -/
def IsF (n k : ℕ) : Prop :=
  (∀ A : Set ℝ, A.Finite → A.ncard = n → Is45 A → ∃ S ⊆ A, IsSidon S ∧ k ≤ S.ncard) ∧
  (∃ A : Set ℝ, A.Finite ∧ A.ncard = n ∧ Is45 A ∧ ∀ S ⊆ A, IsSidon S → S.ncard ≤ k)

/-- **`f(20) = 12`.** -/
theorem f_twenty : IsF 20 12 := by
  refine ⟨fun A hA hn h45 => ?_, ?_⟩
  · obtain ⟨S, hSA, hSid, hS⟩ := EightN.exists_sidon_eightN hA h45 (by omega)
    exact ⟨S, hSA, hSid, by omega⟩
  · obtain ⟨A, hA, hn, h45, hS⟩ := real_witness D₀D₁_45 D₀D₁_sidon
    exact ⟨A, hA, hn.trans D₀D₁_card, h45, hS⟩

/-- **`f(22) = 13`.** -/
theorem f_twentytwo : IsF 22 13 := by
  refine ⟨fun A hA hn h45 => ?_, ?_⟩
  · obtain ⟨S, hSA, hSid, hS⟩ := EightN.exists_sidon_eightN hA h45 (by omega)
    exact ⟨S, hSA, hSid, by omega⟩
  · obtain ⟨A, hA, hn, h45, hS⟩ := real_witness UD₁_45 UD₁_sidon
    exact ⟨A, hA, hn.trans UD₁_card, h45, hS⟩

end OpenProblemsLab.E757.ExactValues
