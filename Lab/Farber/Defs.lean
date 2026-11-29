import Mathlib

/-!
# Farber's conjecture (White's conjecture 12(2) for two bases): statement

White (1980, Conjecture 12) conjectured three basis-exchange properties of matroids. Part (2) for two
bases is often called Farber's conjecture: if `{B₁, B₂}` and `{B₁', B₂'}` are unordered pairs of bases
with the same multiset union, then one can get from the first pair to the second by symmetric
exchanges. A *symmetric exchange* of `(B₁, B₂)` replaces it by `(B₁ - x + y, B₂ - y + x)` for some
`x ∈ B₁`, `y ∈ B₂`, provided both new sets are bases.

Larson (arXiv 2607.02208, Example 1.4 and Theorem 1.5) found a rank-9 binary matroid on 18 elements
where this fails. This file states the conjecture for Mathlib's `Matroid`, and builds the matroid of
a family of vectors (`vecMatroid`), which Mathlib does not have yet.
-/

namespace OpenProblemsLab.Farber

open Set

variable {α : Type*}

/-- One symmetric exchange: the unordered pair `{B₁, B₂}` becomes
`{B₁ - x + y, B₂ - y + x}` for some `x ∈ B₁`, `y ∈ B₂`, where both new sets are bases. -/
def SymmExchStep (M : Matroid α) (p q : Sym2 (Set α)) : Prop :=
  ∃ B₁ B₂ : Set α, ∃ x ∈ B₁, ∃ y ∈ B₂, p = s(B₁, B₂) ∧
    M.IsBase (insert y (B₁ \ {x})) ∧ M.IsBase (insert x (B₂ \ {y})) ∧
    q = s(insert y (B₁ \ {x}), insert x (B₂ \ {y}))

open Classical in
/-- `B₁ ⊎ B₂ = B₁' ⊎ B₂'` as multisets: every element occurs equally often. -/
def SameMultisetUnion (B₁ B₂ B₁' B₂' : Set α) : Prop :=
  ∀ e, (if e ∈ B₁ then 1 else 0) + (if e ∈ B₂ then 1 else 0) =
    ((if e ∈ B₁' then 1 else 0) + (if e ∈ B₂' then 1 else 0) : ℕ)

/-- Farber's conjecture (White's Conjecture 12(2) with two bases) for the matroid `M`. -/
def FarberProperty (M : Matroid α) : Prop :=
  ∀ B₁ B₂ B₁' B₂' : Set α, M.IsBase B₁ → M.IsBase B₂ → M.IsBase B₁' → M.IsBase B₂' →
    SameMultisetUnion B₁ B₂ B₁' B₂' →
    Relation.ReflTransGen (SymmExchStep M) s(B₁, B₂) s(B₁', B₂')

/-- The conjecture as stated: it holds for every finite matroid. -/
def FarberConjecture : Prop :=
  ∀ (α : Type) (M : Matroid α), M.Finite → FarberProperty M

section VecMatroid

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Module.Finite K W]

theorem aug_of_linearIndepOn [Finite α] (v : α → W) ⦃I J : Set α⦄
    (hI : LinearIndepOn K v I) (hJ : LinearIndepOn K v J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K v (insert e I) := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : v '' J ⊆ Submodule.span K (v '' I) := by
    rintro _ ⟨e, heJ, rfl⟩
    by_cases heI : e ∈ I
    · exact Submodule.subset_span ⟨e, heI, rfl⟩
    · by_contra hn
      exact hcon e heJ heI ((linearIndepOn_insert heI).2 ⟨hI, hn⟩)
  have hle : Submodule.span K (v '' J) ≤ Submodule.span K (v '' I) :=
    Submodule.span_le.2 hsub
  have h1 := Submodule.finrank_mono hle
  have hJid : LinearIndepOn K id (v '' J) := hJ.id_image
  have : Fintype (v '' J) := Fintype.ofFinite _
  have : Fintype (v '' I) := Fintype.ofFinite _
  rw [finrank_span_set_eq_card hJid] at h1
  have h2 := finrank_span_le_card (R := K) (v '' I)
  have hJc : (v '' J).toFinset.card = J.ncard := by
    rw [← Set.ncard_eq_toFinset_card', hJ.injOn.ncard_image]
  have hIc : (v '' I).toFinset.card ≤ I.ncard := by
    rw [← Set.ncard_eq_toFinset_card']
    exact Set.ncard_image_le (Set.toFinite I)
  omega

variable (K) in
/-- The matroid on a finite type `α` whose independent sets are the sets of indices of linearly
independent vectors of the family `v`. -/
noncomputable def vecMatroid [Finite α] (v : α → W) : Matroid α :=
  (IndepMatroid.ofFinite (E := univ) finite_univ (fun I => LinearIndepOn K v I)
    (linearIndepOn_empty K v) (fun _ _ hJ hIJ => hJ.mono hIJ)
    (fun _ _ hI hJ hlt => aug_of_linearIndepOn v hI hJ hlt) (fun _ _ => subset_univ _)).matroid

@[simp] theorem vecMatroid_indep [Finite α] (v : α → W) (I : Set α) :
    (vecMatroid K v).Indep I ↔ LinearIndepOn K v I := Iff.rfl

@[simp] theorem vecMatroid_E [Finite α] (v : α → W) : (vecMatroid K v).E = univ := rfl

instance [Finite α] (v : α → W) : (vecMatroid K v).Finite :=
  IndepMatroid.ofFinite_finite _ _ _ _ _ _

end VecMatroid

end OpenProblemsLab.Farber
