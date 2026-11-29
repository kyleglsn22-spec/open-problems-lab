import Mathlib
import Lab.DruryPermanent.Search
/-!
# DR-1: the Drury permanent conjecture fails for real matrices

**Conjecture** (Drury, published by Zhang, *Spec. Matrices* 4 (2016), Eq. (20)).
Let `A = (a_ij)` be an `n × n` positive semidefinite Hermitian matrix, let `B` be `A` with
its first row and column deleted, and let `B_jj` be `B` with its `j`-th row and column
deleted. Then
`(a_11 per B)^2 + (∑_{k=2}^n |a_1k|^2 per B_{k-1,k-1})^2 ≤ (per A)^2`.

Hutchinson (*Spec. Matrices* 5 (2017)) disproved it with a complex `4 × 4` matrix and asked
whether it holds for all *real* positive semidefinite matrices (this would imply the real case
of the Chollet conjecture).

Chalmers (*Electron. J. Linear Algebra* 42 (2026) 730–734, Theorem 2.1) answered no: the
`8 × 8` integer matrix `A = X Xᵀ` with
`X = [1 0 0; 0 0 1; 1 0 3; -1 0 3; 1 -4 -2; -1 4 -2; 1 4 -2; 1 4 2]`
violates the inequality, with `per A = 1204741248`, `per B = 1193136480`,
`per B₂₂ = per B₃₃ = 38965032`, `per B₄₄ = … = per B₇₇ = 23155580`.

This file states the real case (`RealDruryConjecture`, for every order `n + 2 ≥ 2`) and
proves it false (`not_realDruryConjecture`). The permanents are Mathlib's
`Matrix.permanent`; they are computed through the column expansion
`permanent_succ_column_zero` and the kernel checks in `Lab/DruryPermanent/Search.lean`.
-/

open Matrix

namespace OpenProblemsLab.DruryPermanent

/-- The Drury permanent conjecture restricted to real positive semidefinite matrices of order
`n + 2`. Index `0` is the first row and column; `B = A.submatrix Fin.succ Fin.succ`, and for
`j : Fin (n + 1)` the matrix `B.submatrix j.succAbove j.succAbove` is `B` with row and column
`j` deleted, so `A 0 j.succ` and that matrix are `a_1k` and `B_{k-1,k-1}` for `k = j + 2`. -/
def RealDruryConjecture : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ), A.PosSemidef →
    (A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent) ^ 2 +
      (∑ j : Fin (n + 1), |A 0 j.succ| ^ 2 *
        ((A.submatrix Fin.succ Fin.succ).submatrix j.succAbove j.succAbove).permanent) ^ 2
      ≤ A.permanent ^ 2

/-- The permanent commutes with ring homomorphisms. -/
theorem permanent_map {n : Type*} [DecidableEq n] [Fintype n] {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) (M : Matrix n n R) : (M.map f).permanent = f M.permanent := by
  simp [Matrix.permanent, map_sum, map_prod]

/-- Chalmers' matrix over `ℝ`. -/
noncomputable def A : Matrix (Fin 8) (Fin 8) ℝ := Az.map (Int.castRingHom ℝ)

theorem A_posSemidef : A.PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (Xz.map (Int.castRingHom ℝ))
  rwa [conjTranspose_eq_transpose_of_trivial, ← transpose_map, ← Matrix.map_mul, ← Az_eq] at h

theorem perRec_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (M.map (Int.castRingHom ℝ)).permanent = ((perRec m M : ℤ) : ℝ) := by
  rw [permanent_map, perRec_eq]; rfl

theorem minor_perm (k : Fin 8) :
    (Az.submatrix k.succAbove Fin.succ).permanent = perRec 7 (fun a b => Az (k.succAbove a) b.succ) :=
  (perRec_eq _ _).symm

theorem B_permanent : (Az.submatrix Fin.succ Fin.succ).permanent = 1193136480 :=
  (perRec_eq 7 (fun a b => Az a.succ b.succ)).symm.trans perB

theorem Az_permanent : Az.permanent = 1204741248 := by
  rw [permanent_succ_column_zero, Fin.sum_univ_eight]
  simp only [minor_perm, perMinor1, perMinor2, perMinor3, perMinor4, perMinor5, perMinor6,
    perMinor7, Fin.succAbove_zero]
  rw [B_permanent]
  decide

theorem Bjj_perm (j : Fin 7) :
    ((Az.submatrix Fin.succ Fin.succ).submatrix j.succAbove j.succAbove).permanent =
      perRec 6 (fun a b => Az (j.succAbove a).succ (j.succAbove b).succ) :=
  (perRec_eq _ _).symm

/-- **DR-1.** The real Drury permanent conjecture is false (Chalmers' `8 × 8` matrix). -/
theorem not_realDruryConjecture : ¬ RealDruryConjecture := by
  intro h
  have key := h 6 A A_posSemidef
  have hA : A.permanent = 1204741248 := by
    rw [A, permanent_map, Az_permanent]; norm_num
  have hB : (A.submatrix Fin.succ Fin.succ).permanent = 1193136480 := by
    rw [A, submatrix_map, permanent_map, B_permanent]; norm_num
  have hBjj : ∀ j : Fin 7, ((A.submatrix Fin.succ Fin.succ).submatrix j.succAbove
      j.succAbove).permanent =
      ((perRec 6 (fun a b => Az (j.succAbove a).succ (j.succAbove b).succ) : ℤ) : ℝ) := by
    intro j
    rw [A, submatrix_map, submatrix_map, permanent_map, Bjj_perm]; rfl
  rw [hA, hB, Fin.sum_univ_seven] at key
  simp only [hBjj, perBjj0, perBjj1, perBjj2, perBjj3, perBjj4, perBjj5, perBjj6] at key
  simp [A, Az] at key
  norm_num at key

end OpenProblemsLab.DruryPermanent
