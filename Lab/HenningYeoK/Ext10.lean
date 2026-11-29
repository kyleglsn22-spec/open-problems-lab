import Lab.HenningYeoK.Framework
import Lab.HenningYeo.F7Copy

/-! Labelling `Fin 10` by a copy of `F₇` plus `x, v₁, v₂` (moved here from `Claim45`). -/

namespace OpenProblemsLab.HYK

open OpenProblemsLab.HY

variable {α : Type*} [DecidableEq α]

set_option linter.unusedSectionVars false

/-- Extend `g : Fin 7 → α` by `7 ↦ x`, `8 ↦ v₁`, `9 ↦ v₂`. -/
def ext10 (g : Fin 7 → α) (x v₁ v₂ : α) (i : Fin 10) : α :=
  if h : (i : ℕ) < 7 then g ⟨i, h⟩ else if (i : ℕ) = 7 then x else if (i : ℕ) = 8 then v₁ else v₂

lemma ext10_emb (g : Fin 7 → α) (x v₁ v₂ : α) (i : Fin 7) : ext10 g x v₁ v₂ (emb7 i) = g i := by
  simp [ext10, emb7, i.isLt]

lemma ext10_comp (g : Fin 7 → α) (x v₁ v₂ : α) : ext10 g x v₁ v₂ ∘ emb7 = g :=
  funext (ext10_emb g x v₁ v₂)

@[simp] lemma ext10_7 (g : Fin 7 → α) (x v₁ v₂ : α) : ext10 g x v₁ v₂ 7 = x := by simp [ext10]
@[simp] lemma ext10_8 (g : Fin 7 → α) (x v₁ v₂ : α) : ext10 g x v₁ v₂ 8 = v₁ := by simp [ext10]
@[simp] lemma ext10_9 (g : Fin 7 → α) (x v₁ v₂ : α) : ext10 g x v₁ v₂ 9 = v₂ := by simp [ext10]

lemma ext10_injective {g : Fin 7 → α} (hg : Function.Injective g) {x v₁ v₂ : α}
    (h1 : x ≠ v₁) (h2 : x ≠ v₂) (h12 : v₁ ≠ v₂) (hx : ∀ i, g i ≠ x) (hv1 : ∀ i, g i ≠ v₁)
    (hv2 : ∀ i, g i ≠ v₂) : Function.Injective (ext10 g x v₁ v₂) := by
  intro i j hij
  have hi := i.isLt; have hj := j.isLt
  unfold ext10 at hij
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
    | exact absurd hij h1
    | exact absurd hij.symm h1
    | exact absurd hij h2
    | exact absurd hij.symm h2
    | exact absurd hij h12
    | exact absurd hij.symm h12

/-- A transversal of size 3 of `F₇` minus line `l`, meeting `l \ {a}`. -/
lemma F7_tr3 : ∀ l : Fin 5, ∀ a ∈ F7L l, ∃ T ∈ ([{0, 1, 4}, {1, 3, 6}] : List (Finset (Fin 7))),
    (∀ k, k ≠ l → ¬ Disjoint (F7L k) T) ∧ ¬ Disjoint ((F7L l).erase a) T := by decide +kernel


lemma gadget_image {g : Fin 7 → α} (hg : Function.Injective g) (x v₁ v₂ : α) (l : Fin 5)
    (a b : Fin 7) :
    (gadget l a b).image (fun e => e.image (ext10 g x v₁ v₂)) =
      (Finset.univ.erase l).image (ln g) ∪
        {{x, v₁, v₂}, insert v₁ ((ln g l).erase (g b)), insert v₂ ((ln g l).erase (g a))} := by
  unfold gadget
  rw [Finset.image_union, Finset.image_image]
  congr 1
  · refine Finset.image_congr fun i _ => ?_
    simp only [Function.comp, ln, Finset.image_image, ext10_comp]
  · simp only [Finset.image_insert, Finset.image_singleton, Finset.image_image, ext10_comp,
      ext10_7, ext10_8, ext10_9, ln, Finset.image_erase hg]


/-- An edge `f ∋ v` with `f \ {v} ⊆ S₀`, `|S₀| = 3`, `v ∉ S₀` is `{v} ∪ (S₀ \ {b})`. -/
lemma edge_form {S₀ f : Finset α} {v : α} (hf3 : f.card = 3) (hv : v ∈ f)
    (hsub : f.erase v ⊆ S₀) (hS03 : S₀.card = 3) (hvS : v ∉ S₀) :
    ∃ b ∈ S₀, f = insert v (S₀.erase b) ∧ b ∉ f := by
  have hc : (S₀ \ f.erase v).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hv, hf3, hS03]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
  have hbS : b ∈ S₀ \ f.erase v := hb ▸ Finset.mem_singleton_self b
  rw [Finset.mem_sdiff] at hbS
  have hbf : b ∉ f := fun h' => hbS.2 (Finset.mem_erase.2 ⟨fun hbv => hvS (hbv ▸ hbS.1), h'⟩)
  refine ⟨b, hbS.1, ?_, hbf⟩
  have heq : f.erase v = S₀.erase b := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => Finset.mem_erase.2 ⟨fun hwb => ?_, hsub hw⟩)
      ?_
    · exact hbS.2 (hwb ▸ hw)
    · rw [Finset.card_erase_of_mem hbS.1, Finset.card_erase_of_mem hv, hf3, hS03]
  rw [← heq, Finset.insert_erase hv]

end OpenProblemsLab.HYK
