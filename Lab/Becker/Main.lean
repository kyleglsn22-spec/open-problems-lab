import Mathlib

/-!
# Becker's conjecture on compositions of diagonal forms is false

Write `S_d(X) = x₁^d + ⋯ + x_r^d`. A *rational composition of degree `d` and size `[r, s, n]`* over a
field `F` is an identity
  `S_d(X) · S_d(Y) = z₁^d + ⋯ + z_n^d`
with nonzero `z_ν` in the rational function field `F(X, Y)` (here `X = (x₁, …, x_r)` and
`Y = (y₁, …, y_s)` are disjoint tuples of independent variables).

Becker's conjecture, as recorded by Shapiro (*Compositions of Quadratic Forms*, 2000): if `d > 2`,
`char F ∤ d!`, and such an identity holds, then `n ≥ r s`.

Huang–Liu–Lu–Tang (arXiv 2611.11750, Theorem 3.2) observe that the finite-difference identity
`(P - 1)³ + (P + 1)³ + (-P)³ + (-P)³ = 6 P` already gives a composition of size `[r, s, 4]` over `ℚ`
for `d = 3`, taking `P = S₃(X) S₃(Y) / 6`. With `r = s = 3` this has `4 < 9 = r s` summands.
-/

namespace OpenProblemsLab.Becker

open MvPolynomial

/-- `S_d` of the `X` variables (left summand) in `F[X, Y]`. -/
noncomputable def sX (F : Type*) [Field F] (r s d : ℕ) : MvPolynomial (Fin r ⊕ Fin s) F :=
  ∑ i : Fin r, X (Sum.inl i) ^ d

/-- `S_d` of the `Y` variables (right summand) in `F[X, Y]`. -/
noncomputable def sY (F : Type*) [Field F] (r s d : ℕ) : MvPolynomial (Fin r ⊕ Fin s) F :=
  ∑ j : Fin s, X (Sum.inr j) ^ d

/-- A rational composition of degree `d` and size `[r, s, n]` over `F`: nonzero rational functions
`z₁, …, z_n ∈ F(X, Y)` with `S_d(X) S_d(Y) = ∑ z_ν^d`. -/
def IsRationalComposition (F : Type*) [Field F] (r s n d : ℕ) : Prop :=
  ∃ z : Fin n → FractionRing (MvPolynomial (Fin r ⊕ Fin s) F),
    (∀ ν, z ν ≠ 0) ∧
    algebraMap _ (FractionRing (MvPolynomial (Fin r ⊕ Fin s) F)) (sX F r s d * sY F r s d) =
      ∑ ν, z ν ^ d

/-- Becker's conjecture (as stated by Shapiro): for every field `F`, all `r s n` and `d > 2` with
`char F ∤ d!`, a rational composition of size `[r, s, n]` forces `n ≥ r s`. -/
def BeckerConjecture : Prop :=
  ∀ (F : Type) [Field F] (r s n d : ℕ), 2 < d → ¬ (ringChar F ∣ d.factorial) →
    IsRationalComposition F r s n d → r * s ≤ n

/-- `P = S₃(X) S₃(Y) / 6` for `r = s = 3`. -/
noncomputable def P : MvPolynomial (Fin 3 ⊕ Fin 3) ℚ := C (1 / 6) * (sX ℚ 3 3 3 * sY ℚ 3 3 3)

/-- The four summands `P - 1, P + 1, -P, -P`. -/
noncomputable def zp : Fin 4 → MvPolynomial (Fin 3 ⊕ Fin 3) ℚ :=
  ![P - 1, P + 1, -P, -P]

lemma sum_zp : ∑ ν, zp ν ^ 3 = sX ℚ 3 3 3 * sY ℚ 3 3 3 := by
  simp only [Fin.sum_univ_four, zp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, P]
  have h6 : (C (1 / 6 : ℚ) : MvPolynomial (Fin 3 ⊕ Fin 3) ℚ) * 6 = 1 := by
    rw [show (6 : MvPolynomial (Fin 3 ⊕ Fin 3) ℚ) = C 6 from (map_ofNat C 6).symm, ← C_mul]; norm_num
  linear_combination (sX ℚ 3 3 3 * sY ℚ 3 3 3) * h6

/-- Evaluating everything at the all-ones point gives `P = 3/2`. -/
lemma eval_P : eval (fun _ => (1 : ℚ)) P = 3 / 2 := by
  simp [P, sX, sY]; norm_num

lemma zp_ne_zero (ν : Fin 4) : zp ν ≠ 0 := by
  intro h
  have := congrArg (eval (fun _ => (1 : ℚ))) h
  fin_cases ν <;> simp [zp, eval_P] at this <;> norm_num at this

theorem isRationalComposition_three : IsRationalComposition ℚ 3 3 4 3 := by
  refine ⟨fun ν => algebraMap _ _ (zp ν), fun ν => ?_, ?_⟩
  · exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (zp_ne_zero ν)
  · rw [← sum_zp, map_sum]
    simp [map_pow]

/-- **Becker's conjecture is false**: over `ℚ`, `S₃(x₁,x₂,x₃) · S₃(y₁,y₂,y₃)` is a sum of four cubes
of nonzero rational functions, although `r s = 9 > 4`. -/
theorem not_beckerConjecture : ¬ BeckerConjecture := by
  intro h
  have := h ℚ 3 3 4 3 (by norm_num) (by simp [Nat.factorial_ne_zero]) isRationalComposition_three
  norm_num at this

end OpenProblemsLab.Becker
