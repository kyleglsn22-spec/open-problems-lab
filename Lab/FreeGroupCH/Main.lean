import Mathlib

/-!
# A Cayley–Hamilton question for free groups (Kourovka Notebook 17.32) has a negative answer

Kourovka Problem 17.32: let `w ∈ F_n` and `φ ∈ Aut(F_n)`. If `w, φ(w), …, φⁿ(w)` generate `F_n`, must
`w, φ(w), …, φⁿ⁻¹(w)` already generate `F_n`? (Over `ℤⁿ` the answer is yes, by Cayley–Hamilton.)

Ionin–Semidetnov (arXiv 2608.29219, Answer 8.2): no, already for `n = 2`. Take `F₂ = ⟨x, y⟩`, `w = xy`,
`φ(x) = yx`, `φ(y) = x`. Then `x = w⁻² φ²(w)` and `y = x⁻¹ w`, so `w, φ(w), φ²(w)` generate `F₂`; but the map
`π : F₂ → S₃`, `x ↦ (1 2 3)`, `y ↦ (2 3)` sends both `w` and `φ(w)` to `(1 2)`, so `⟨w, φ(w)⟩` is proper.
-/

namespace OpenProblemsLab.FreeGroupCH

open FreeGroup

/-- Kourovka 17.32 (in the form "the answer is yes"). -/
def KourovkaQuestion : Prop :=
  ∀ (n : ℕ) (w : FreeGroup (Fin n)) (φ : MulAut (FreeGroup (Fin n))),
    Subgroup.closure (Set.range fun i : Fin (n + 1) => (φ ^ (i : ℕ)) w) = ⊤ →
    Subgroup.closure (Set.range fun i : Fin n => (φ ^ (i : ℕ)) w) = ⊤

abbrev F := FreeGroup (Fin 2)
abbrev x : F := of 0
abbrev y : F := of 1

/-- `x ↦ yx`, `y ↦ x`. -/
def fHom : F →* F := lift ![y * x, x]
/-- `x ↦ y`, `y ↦ xy⁻¹`. -/
def gHom : F →* F := lift ![y, x * y⁻¹]

lemma f_comp_g : fHom.comp gHom = MonoidHom.id F := by
  ext i; fin_cases i <;> simp [fHom, gHom]

lemma g_comp_f : gHom.comp fHom = MonoidHom.id F := by
  ext i; fin_cases i <;> simp [fHom, gHom]

/-- The automorphism `φ`. -/
def φ : MulAut F :=
  { toFun := fHom, invFun := gHom,
    left_inv := fun a => by simpa using DFunLike.congr_fun g_comp_f a,
    right_inv := fun a => by simpa using DFunLike.congr_fun f_comp_g a,
    map_mul' := fHom.map_mul }

lemma φ_apply (a : F) : φ a = fHom a := rfl

abbrev w : F := x * y

lemma φw : φ w = y * x * x := by simp [φ_apply, fHom, mul_assoc]
lemma φφw : (φ ^ 2) w = x * y * x * y * x := by
  rw [pow_two, MulAut.mul_apply, φw]; simp [φ_apply, fHom, mul_assoc]

/-- `w, φ(w), φ²(w)` generate `F₂`. -/
lemma closure_three : Subgroup.closure (Set.range fun i : Fin 3 => (φ ^ (i : ℕ)) w) = ⊤ := by
  set H := Subgroup.closure (Set.range fun i : Fin 3 => (φ ^ (i : ℕ)) w)
  have hw : w ∈ H := Subgroup.subset_closure ⟨0, by simp⟩
  have hw2 : x * y * x * y * x ∈ H := Subgroup.subset_closure ⟨2, by simpa using φφw⟩
  have hx : x ∈ H := by
    have : x = (w⁻¹ * w⁻¹) * (x * y * x * y * x) := by group
    rw [this]; exact H.mul_mem (H.mul_mem (H.inv_mem hw) (H.inv_mem hw)) hw2
  have hy : y ∈ H := by
    have : y = x⁻¹ * w := by group
    rw [this]; exact H.mul_mem (H.inv_mem hx) hw
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

/-- `π : F₂ → S₃`, `x ↦ (0 1 2)`, `y ↦ (1 2)`. -/
def π : F →* Equiv.Perm (Fin 3) := lift ![finRotate 3, Equiv.swap 1 2]

/-- The subgroup `π⁻¹(Stab(2))`. -/
def K : Subgroup F := (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap π

lemma w_mem_K : w ∈ K := by
  simp only [K, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, π]
  decide

lemma φw_mem_K : φ w ∈ K := by
  rw [φw]
  simp only [K, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, π]
  decide

lemma x_not_mem_K : x ∉ K := by
  simp only [K, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, π, lift_apply_of]
  decide

/-- `w, φ(w)` do not generate `F₂`. -/
lemma closure_two_ne_top : Subgroup.closure (Set.range fun i : Fin 2 => (φ ^ (i : ℕ)) w) ≠ ⊤ := by
  intro h
  have hle : Subgroup.closure (Set.range fun i : Fin 2 => (φ ^ (i : ℕ)) w) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simpa using w_mem_K
    · simpa using φw_mem_K
  exact x_not_mem_K (hle (h ▸ Subgroup.mem_top x))

/-- **Kourovka 17.32 has a negative answer** (for `n = 2`). -/
theorem not_kourovkaQuestion : ¬ KourovkaQuestion := fun h =>
  closure_two_ne_top (h 2 w φ closure_three)

end OpenProblemsLab.FreeGroupCH
