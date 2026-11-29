import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.Perm.Fin
/-!
# DR-1 (basic part): a computable permanent and Chalmers' matrix

Part of claim DR-1, see `Lab/DruryPermanent/Main.lean`.

* `permanent_succ_column_zero`: expansion of the permanent along column `0`
  (the permanent analogue of Mathlib's `Matrix.det_succ_column_zero`).
* `perRec`: the permanent computed by that expansion, small enough for the kernel.
* `perRec_eq`: `perRec` agrees with Mathlib's `Matrix.permanent`.
* `Az`: the integer `8 × 8` matrix `X Xᵀ` of Chalmers (ELA 42 (2026) 730–734, Theorem 2.1).
-/

open Matrix Equiv

namespace OpenProblemsLab.DruryPermanent

/-- Expansion of the permanent along column `0`. -/
theorem permanent_succ_column_zero {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    permanent A = ∑ i : Fin n.succ, A i 0 * permanent (A.submatrix i.succAbove Fin.succ) := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_zero, Equiv.swap_self,
      Equiv.coe_refl, id, of_apply]
  · rw [← permanent_permute_cols (Fin.cycleRange i), Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, submatrix_apply, of_apply, id,
      Fin.succAbove_cycleRange]

/-- The permanent of an integer matrix, computed by expansion along column `0`. -/
def perRec : (n : ℕ) → (Fin n → Fin n → ℤ) → ℤ
  | 0, _ => 1
  | n + 1, A =>
    (List.ofFn fun i : Fin (n + 1) => A i 0 * perRec n (fun a b => A (i.succAbove a) b.succ)).sum

theorem perRec_eq : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ), perRec n A = permanent A
  | 0, A => by simp only [perRec]; exact Matrix.permanent_isEmpty.symm
  | n + 1, A => by
    rw [permanent_succ_column_zero]
    simp only [perRec, List.sum_ofFn]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg _ (perRec_eq n _)

/-- One step of `perRec`, written as a `Finset` sum. -/
theorem perRec_succ (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℤ) :
    perRec (n + 1) A = ∑ i : Fin (n + 1), A i 0 * perRec n (fun a b => A (i.succAbove a) b.succ) := by
  simp only [perRec, List.sum_ofFn]

/-- Chalmers' Gram factor `X` (rows of an `8 × 3` integer matrix). -/
def Xz : Matrix (Fin 8) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 0, 1; 1, 0, 3; -1, 0, 3; 1, -4, -2; -1, 4, -2; 1, 4, -2; 1, 4, 2]

/-- Chalmers' matrix `A = X Xᵀ`, written out entry by entry. -/
def Az : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 1, -1, 1, -1, 1, 1;
     0, 1, 3, 3, -2, -2, -2, 2;
     1, 3, 10, 8, -5, -7, -5, 7;
     -1, 3, 8, 10, -7, -5, -7, 5;
     1, -2, -5, -7, 21, -13, -11, -19;
     -1, -2, -7, -5, -13, 21, 19, 11;
     1, -2, -5, -7, -11, 19, 21, 13;
     1, 2, 7, 5, -19, 11, 13, 21]

theorem Az_eq : Az = Xz * Xzᵀ := by decide

end OpenProblemsLab.DruryPermanent
