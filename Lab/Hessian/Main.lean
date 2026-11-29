import Mathlib

/-!
# HC-5: the Hessian conjecture fails in five variables (Meng–Yang)

G. Meng and L. Yang, *A five-variable counterexample to the Hessian conjecture, and the
low-dimensional status of the Jacobian and Hessian conjectures*, arXiv:2607.22198 (v2),
exhibit an integer polynomial `Ψ` in five variables, of degree 14, whose Hessian determinant
is the constant `128` but whose gradient map is not injective: `∇Ψ(P₊) = ∇Ψ(P₋)` for
`P± = (±1, ∓3/2, 0, 0, 0)`. Their proof is by hand, with SymPy verification scripts; this file
gives a self-contained Lean proof.

`Ψ = A² + 13 A + 2 B`, where `A = y · F₁`, `B = y · F₀` and `F₀ + x₃ F₁` is Alpöge's
polynomial map with Jacobian determinant `-2`.

Proof outline. The Hessian of `Ψ` has the block shape of `key_det` below (the lower-right
`3 × 3` block is `2 F₁ F₁ᵀ`), so its determinant is `32` times the square of a `3 × 3`
determinant, and that determinant is the Jacobian of Alpöge's map evaluated at
`x₃ = A + 13/2`, namely `-2` (`jac`). Hence `det Hess Ψ = 32 · 4 = 128`.

The conjecture is stated in a weak form ("the gradient map is injective"); the usual form
(the formal Legendre transform is a polynomial, so `∇φ` has a polynomial inverse) implies it,
so its negation is the stronger statement.
-/

namespace OpenProblemsLab.Hessian

open MvPolynomial

private theorem sa_2_0_0 : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) := by decide
private theorem sa_2_1_0 : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) := by decide
private theorem sa_3_0_0 : Fin.succAbove (0 : Fin 3) (0 : Fin 2) = (1 : Fin 3) := by decide
private theorem sa_3_0_1 : Fin.succAbove (0 : Fin 3) (1 : Fin 2) = (2 : Fin 3) := by decide
private theorem sa_3_1_0 : Fin.succAbove (1 : Fin 3) (0 : Fin 2) = (0 : Fin 3) := by decide
private theorem sa_3_1_1 : Fin.succAbove (1 : Fin 3) (1 : Fin 2) = (2 : Fin 3) := by decide
private theorem sa_3_2_0 : Fin.succAbove (2 : Fin 3) (0 : Fin 2) = (0 : Fin 3) := by decide
private theorem sa_3_2_1 : Fin.succAbove (2 : Fin 3) (1 : Fin 2) = (1 : Fin 3) := by decide
private theorem sa_4_0_0 : Fin.succAbove (0 : Fin 4) (0 : Fin 3) = (1 : Fin 4) := by decide
private theorem sa_4_0_1 : Fin.succAbove (0 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem sa_4_0_2 : Fin.succAbove (0 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem sa_4_1_0 : Fin.succAbove (1 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem sa_4_1_1 : Fin.succAbove (1 : Fin 4) (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem sa_4_1_2 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem sa_4_2_0 : Fin.succAbove (2 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem sa_4_2_1 : Fin.succAbove (2 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem sa_4_2_2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem sa_4_3_0 : Fin.succAbove (3 : Fin 4) (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem sa_4_3_1 : Fin.succAbove (3 : Fin 4) (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem sa_4_3_2 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = (2 : Fin 4) := by decide
private theorem sa_5_0_0 : Fin.succAbove (0 : Fin 5) (0 : Fin 4) = (1 : Fin 5) := by decide
private theorem sa_5_0_1 : Fin.succAbove (0 : Fin 5) (1 : Fin 4) = (2 : Fin 5) := by decide
private theorem sa_5_0_2 : Fin.succAbove (0 : Fin 5) (2 : Fin 4) = (3 : Fin 5) := by decide
private theorem sa_5_0_3 : Fin.succAbove (0 : Fin 5) (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem sa_5_1_0 : Fin.succAbove (1 : Fin 5) (0 : Fin 4) = (0 : Fin 5) := by decide
private theorem sa_5_1_1 : Fin.succAbove (1 : Fin 5) (1 : Fin 4) = (2 : Fin 5) := by decide
private theorem sa_5_1_2 : Fin.succAbove (1 : Fin 5) (2 : Fin 4) = (3 : Fin 5) := by decide
private theorem sa_5_1_3 : Fin.succAbove (1 : Fin 5) (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem sa_5_2_0 : Fin.succAbove (2 : Fin 5) (0 : Fin 4) = (0 : Fin 5) := by decide
private theorem sa_5_2_1 : Fin.succAbove (2 : Fin 5) (1 : Fin 4) = (1 : Fin 5) := by decide
private theorem sa_5_2_2 : Fin.succAbove (2 : Fin 5) (2 : Fin 4) = (3 : Fin 5) := by decide
private theorem sa_5_2_3 : Fin.succAbove (2 : Fin 5) (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem sa_5_3_0 : Fin.succAbove (3 : Fin 5) (0 : Fin 4) = (0 : Fin 5) := by decide
private theorem sa_5_3_1 : Fin.succAbove (3 : Fin 5) (1 : Fin 4) = (1 : Fin 5) := by decide
private theorem sa_5_3_2 : Fin.succAbove (3 : Fin 5) (2 : Fin 4) = (2 : Fin 5) := by decide
private theorem sa_5_3_3 : Fin.succAbove (3 : Fin 5) (3 : Fin 4) = (4 : Fin 5) := by decide
private theorem sa_5_4_0 : Fin.succAbove (4 : Fin 5) (0 : Fin 4) = (0 : Fin 5) := by decide
private theorem sa_5_4_1 : Fin.succAbove (4 : Fin 5) (1 : Fin 4) = (1 : Fin 5) := by decide
private theorem sa_5_4_2 : Fin.succAbove (4 : Fin 5) (2 : Fin 4) = (2 : Fin 5) := by decide
private theorem sa_5_4_3 : Fin.succAbove (4 : Fin 5) (3 : Fin 4) = (3 : Fin 5) := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The determinant identity behind the counterexample: a `5 × 5` matrix whose lower-right
`3 × 3` block is `2 f fᵀ` and whose off-diagonal blocks are `2 (c fᵀ + q)`, `2 (f cᵀ + r)` has
determinant `32 · det(q; f) · det(rᵀ; f)`, whatever the upper-left block. -/
theorem key_det {R : Type*} [CommRing R] (t00 t01 t10 t11 c0 c1 f0 f1 f2
    q00 q01 q02 q10 q11 q12 r00 r01 r10 r11 r20 r21 : R) :
    (Matrix.of ![![t00, t01, 2 * (c0 * f0 + q00), 2 * (c0 * f1 + q01), 2 * (c0 * f2 + q02)],
      ![t10, t11, 2 * (c1 * f0 + q10), 2 * (c1 * f1 + q11), 2 * (c1 * f2 + q12)],
      ![2 * (f0 * c0 + r00), 2 * (f0 * c1 + r01), 2 * (f0 * f0), 2 * (f0 * f1), 2 * (f0 * f2)],
      ![2 * (f1 * c0 + r10), 2 * (f1 * c1 + r11), 2 * (f1 * f0), 2 * (f1 * f1), 2 * (f1 * f2)],
      ![2 * (f2 * c0 + r20), 2 * (f2 * c1 + r21), 2 * (f2 * f0), 2 * (f2 * f1), 2 * (f2 * f2)]]).det =
    32 * (Matrix.of ![![q00, q01, q02], ![q10, q11, q12], ![f0, f1, f2]]).det *
      (Matrix.of ![![r00, r10, r20], ![r01, r11, r21], ![f0, f1, f2]]).det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove_zero,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.one_succAbove_zero,
    Fin.one_succAbove_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_succ, sa_2_0_0, sa_2_1_0, sa_3_0_0, sa_3_0_1, sa_3_1_0, sa_3_1_1, sa_3_2_0, sa_3_2_1, sa_4_0_0, sa_4_0_1, sa_4_0_2, sa_4_1_0, sa_4_1_1, sa_4_1_2, sa_4_2_0, sa_4_2_1, sa_4_2_2, sa_4_3_0, sa_4_3_1, sa_4_3_2, sa_5_0_0, sa_5_0_1, sa_5_0_2, sa_5_0_3, sa_5_1_0, sa_5_1_1, sa_5_1_2, sa_5_1_3, sa_5_2_0, sa_5_2_1, sa_5_2_2, sa_5_2_3, sa_5_3_0, sa_5_3_1, sa_5_3_2, sa_5_3_3, sa_5_4_0, sa_5_4_1, sa_5_4_2, sa_5_4_3]
  ring


/-! ### The Meng–Yang polynomial -/

/-- Polynomials in the five variables `x₁ = X 0`, `x₂ = X 1`, `y₁ = X 2`, `y₂ = X 3`, `y₃ = X 4`. -/
abbrev R := MvPolynomial (Fin 5) ℚ

theorem pderiv_ofNat (i : Fin 5) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat n) : R) = 0 := by
  rw [show (OfNat.ofNat n : R) = ((OfNat.ofNat n : ℕ) : R) from (Nat.cast_ofNat).symm]
  exact Derivation.map_natCast _ _

/-- `F₁ = (u³, 3 x₁ u², -x₁³)` with `u = 1 + x₁ x₂`. -/
noncomputable def F1 : Fin 3 → R :=
  ![(1 + X 0 * X 1) ^ 3, 3 * X 0 * (1 + X 0 * X 1) ^ 2, -(X 0 ^ 3)]

/-- `F₀`, the `x₃`-free part of Alpöge's polynomial map `F = F₀ + x₃ F₁`. -/
noncomputable def F0 : Fin 3 → R :=
  ![3 * X 0 ^ 2 * X 1 ^ 4 + 7 * X 0 * X 1 ^ 3 + 4 * X 1 ^ 2,
    9 * X 0 ^ 2 * X 1 ^ 3 + 12 * X 0 * X 1 ^ 2 + X 1,
    -3 * X 0 ^ 2 * X 1 + 2 * X 0]

/-- `A = y · F₁`. -/
noncomputable def A : R := X 2 * F1 0 + X 3 * F1 1 + X 4 * F1 2

/-- `B = y · F₀`. -/
noncomputable def B : R := X 2 * F0 0 + X 3 * F0 1 + X 4 * F0 2

/-- The Meng–Yang counterexample `Ψ = A² + 13 A + 2 B` (degree 14, five variables). -/
noncomputable def Psi : R := A ^ 2 + 13 * A + 2 * B

/-- The Hessian matrix of a polynomial. -/
noncomputable def hess {n : ℕ} (φ : MvPolynomial (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℚ) :=
  Matrix.of fun i j => pderiv i (pderiv j φ)

/-- The gradient map `ℚⁿ → ℚⁿ` of a polynomial. -/
noncomputable def gradMap {n : ℕ} (φ : MvPolynomial (Fin n) ℚ) : (Fin n → ℚ) → (Fin n → ℚ) :=
  fun x i => eval x (pderiv i φ)

/-- **The Hessian conjecture in `n` variables** (in the weak form "the gradient map is
injective"): if the Hessian determinant of a polynomial `φ` is a nonzero constant, then `∇φ`
is injective. The paper's HC_n asks for the formal Legendre transform `φ^L` to be a polynomial;
by its Lemma 2.4 `∇φ^L` is then a global inverse of `∇φ`, so HC_n implies this weak form and
refuting the weak form refutes HC_n. -/
def HessianConjectureDim (n : ℕ) : Prop :=
  ∀ φ : MvPolynomial (Fin n) ℚ, (∃ c : ℚ, c ≠ 0 ∧ (hess φ).det = C c) →
    Function.Injective (gradMap φ)

/-- The Hessian conjecture in every dimension. -/
def HessianConjecture : Prop := ∀ n : ℕ, HessianConjectureDim n

/-! ### Derivatives -/

/-- `∂ₐF₀` for `a = x₁, x₂`. -/
noncomputable def dF0 : Fin 2 → Fin 3 → R :=
  ![![X 1 ^ 3 * (6 * X 0 * X 1 + 7), 6 * X 1 ^ 2 * (3 * X 0 * X 1 + 2), -2 * (3 * X 0 * X 1 - 1)],
    ![X 1 * (12 * X 0 ^ 2 * X 1 ^ 2 + 21 * X 0 * X 1 + 8), 27 * X 0 ^ 2 * X 1 ^ 2 + 24 * X 0 * X 1 + 1,
      -3 * X 0 ^ 2]]

/-- `∂ₐF₁` for `a = x₁, x₂`. -/
noncomputable def dF1 : Fin 2 → Fin 3 → R :=
  ![![3 * X 1 * (1 + X 0 * X 1) ^ 2, 3 * (1 + X 0 * X 1) * (3 * X 0 * X 1 + 1), -3 * X 0 ^ 2],
    ![3 * X 0 * (1 + X 0 * X 1) ^ 2, 6 * X 0 ^ 2 * (1 + X 0 * X 1), 0]]

/-- `q_{a i} = ∂ₐF₀ᵢ + (A + 13/2) ∂ₐF₁ᵢ`: the Jacobian of `F` at `x₃ = A + 13/2`. -/
noncomputable def q (a : Fin 2) (i : Fin 3) : R := dF0 a i + (A + C (13 / 2)) * dF1 a i

/-- The Jacobian determinant of Alpöge's map `F₀ + x₃ F₁` is `-2`. -/
theorem jac (x1 x2 s : R) :
    (Matrix.of ![
      ![x2 ^ 3 * (6 * x1 * x2 + 7) + s * (3 * x2 * (1 + x1 * x2) ^ 2),
        6 * x2 ^ 2 * (3 * x1 * x2 + 2) + s * (3 * (1 + x1 * x2) * (3 * x1 * x2 + 1)),
        -2 * (3 * x1 * x2 - 1) + s * (-3 * x1 ^ 2)],
      ![x2 * (12 * x1 ^ 2 * x2 ^ 2 + 21 * x1 * x2 + 8) + s * (3 * x1 * (1 + x1 * x2) ^ 2),
        27 * x1 ^ 2 * x2 ^ 2 + 24 * x1 * x2 + 1 + s * (6 * x1 ^ 2 * (1 + x1 * x2)),
        -3 * x1 ^ 2 + s * 0],
      ![(1 + x1 * x2) ^ 3, 3 * x1 * (1 + x1 * x2) ^ 2, -(x1 ^ 3)]]).det = -2 := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem F1_y2 (i : Fin 3) : pderiv 2 (F1 i) = 0 := by
  fin_cases i <;> simp [F1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F1_y3 (i : Fin 3) : pderiv 3 (F1 i) = 0 := by
  fin_cases i <;> simp [F1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F1_y4 (i : Fin 3) : pderiv 4 (F1 i) = 0 := by
  fin_cases i <;> simp [F1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F0_y2 (i : Fin 3) : pderiv 2 (F0 i) = 0 := by
  fin_cases i <;> simp [F0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F0_y3 (i : Fin 3) : pderiv 3 (F0 i) = 0 := by
  fin_cases i <;> simp [F0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F0_y4 (i : Fin 3) : pderiv 4 (F0 i) = 0 := by
  fin_cases i <;> simp [F0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_0_y2 (i : Fin 3) : pderiv 2 (dF1 0 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_0_y3 (i : Fin 3) : pderiv 3 (dF1 0 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_0_y4 (i : Fin 3) : pderiv 4 (dF1 0 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_1_y2 (i : Fin 3) : pderiv 2 (dF1 1 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_1_y3 (i : Fin 3) : pderiv 3 (dF1 1 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF1_1_y4 (i : Fin 3) : pderiv 4 (dF1 1 i) = 0 := by
  fin_cases i <;> simp [dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_0_y2 (i : Fin 3) : pderiv 2 (dF0 0 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_0_y3 (i : Fin 3) : pderiv 3 (dF0 0 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_0_y4 (i : Fin 3) : pderiv 4 (dF0 0 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_1_y2 (i : Fin 3) : pderiv 2 (dF0 1 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_1_y3 (i : Fin 3) : pderiv 3 (dF0 1 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem dF0_1_y4 (i : Fin 3) : pderiv 4 (dF0 1 i) = 0 := by
  fin_cases i <;> simp [dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat]

theorem F1_x0 (i : Fin 3) : pderiv 0 (F1 i) = dF1 0 i := by
  fin_cases i <;> simp [F1, dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat] <;> ring

theorem F1_x1 (i : Fin 3) : pderiv 1 (F1 i) = dF1 1 i := by
  fin_cases i <;> simp [F1, dF1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat] <;> ring

theorem F0_x0 (i : Fin 3) : pderiv 0 (F0 i) = dF0 0 i := by
  fin_cases i <;> simp [F0, dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat] <;> ring

theorem F0_x1 (i : Fin 3) : pderiv 1 (F0 i) = dF0 1 i := by
  fin_cases i <;> simp [F0, dF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat] <;> ring

theorem A_y2 : pderiv 2 A = F1 0 := by
  simp [A, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem A_y3 : pderiv 3 A = F1 1 := by
  simp [A, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem A_y4 : pderiv 4 A = F1 2 := by
  simp [A, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem A_x0 : pderiv 0 A = X 2 * dF1 0 0 + X 3 * dF1 0 1 + X 4 * dF1 0 2 := by
  simp [A, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4, F1_x0, F1_x1, F0_x0, F0_x1]

theorem A_x1 : pderiv 1 A = X 2 * dF1 1 0 + X 3 * dF1 1 1 + X 4 * dF1 1 2 := by
  simp [A, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4, F1_x0, F1_x1, F0_x0, F0_x1]

theorem B_y2 : pderiv 2 B = F0 0 := by
  simp [B, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem B_y3 : pderiv 3 B = F0 1 := by
  simp [B, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem B_y4 : pderiv 4 B = F0 2 := by
  simp [B, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4]

theorem B_x0 : pderiv 0 B = X 2 * dF0 0 0 + X 3 * dF0 0 1 + X 4 * dF0 0 2 := by
  simp [B, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4, F1_x0, F1_x1, F0_x0, F0_x1]

theorem B_x1 : pderiv 1 B = X 2 * dF0 1 0 + X 3 * dF0 1 1 + X 4 * dF0 1 2 := by
  simp [B, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_of_ne, pderiv_ofNat, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4, F1_x0, F1_x1, F0_x0, F0_x1]

theorem pderiv_Psi (l : Fin 5) :
    pderiv l Psi = 2 * A * pderiv l A + 13 * pderiv l A + 2 * pderiv l B := by
  simp [Psi, Derivation.leibniz, Derivation.leibniz_pow, pderiv_ofNat]
  ring

theorem h13 : C (13 / 2 : ℚ) * 2 = (13 : R) := by
  rw [← map_ofNat C 2, ← C_mul, ← map_ofNat C 13]; norm_num

set_option maxHeartbeats 4000000 in
/-- The Hessian of `Ψ` has the block shape of `key_det`. -/
theorem hess_eq : hess Psi = Matrix.of
    ![![hess Psi 0 0, hess Psi 0 1, 2 * (pderiv 0 A * F1 0 + q 0 0), 2 * (pderiv 0 A * F1 1 + q 0 1),
        2 * (pderiv 0 A * F1 2 + q 0 2)],
      ![hess Psi 1 0, hess Psi 1 1, 2 * (pderiv 1 A * F1 0 + q 1 0), 2 * (pderiv 1 A * F1 1 + q 1 1),
        2 * (pderiv 1 A * F1 2 + q 1 2)],
      ![2 * (F1 0 * pderiv 0 A + q 0 0), 2 * (F1 0 * pderiv 1 A + q 1 0), 2 * (F1 0 * F1 0),
        2 * (F1 0 * F1 1), 2 * (F1 0 * F1 2)],
      ![2 * (F1 1 * pderiv 0 A + q 0 1), 2 * (F1 1 * pderiv 1 A + q 1 1), 2 * (F1 1 * F1 0),
        2 * (F1 1 * F1 1), 2 * (F1 1 * F1 2)],
      ![2 * (F1 2 * pderiv 0 A + q 0 2), 2 * (F1 2 * pderiv 1 A + q 1 2), 2 * (F1 2 * F1 0),
        2 * (F1 2 * F1 1), 2 * (F1 2 * F1 2)]] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [hess, q, pderiv_Psi, Derivation.leibniz, pderiv_ofNat, A_y2, A_y3, A_y4, B_y2, B_y3, B_y4, A_x0, A_x1, B_x0, B_x1, F1_y2, F1_y3, F1_y4, F0_y2, F0_y3, F0_y4, dF1_0_y2, dF1_0_y3, dF1_0_y4, dF1_1_y2, dF1_1_y3, dF1_1_y4, dF0_0_y2, dF0_0_y3, dF0_0_y4, dF0_1_y2, dF0_1_y3, dF0_1_y4, F1_x0, F1_x1, F0_x0, F0_x1]
  all_goals first
    | ring1
    | linear_combination (-(dF1 0 0)) * h13
    | linear_combination (-(dF1 0 1)) * h13
    | linear_combination (-(dF1 0 2)) * h13
    | linear_combination (-(dF1 1 0)) * h13
    | linear_combination (-(dF1 1 1)) * h13
    | linear_combination (-(dF1 1 2)) * h13


/-- The `3 × 3` block determinant is Alpöge's Jacobian, `-2`. -/
theorem det_q : (Matrix.of ![![q 0 0, q 0 1, q 0 2], ![q 1 0, q 1 1, q 1 2],
    ![F1 0, F1 1, F1 2]]).det = -2 := by
  simp only [q, dF0, dF1, F1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.cons_val_fin_one]
  exact jac (X 0) (X 1) (A + C (13 / 2))

/-- **The Hessian determinant of `Ψ` is the nonzero constant `128`.** -/
theorem det_hess_Psi : (hess Psi).det = C 128 := by
  rw [hess_eq, key_det, det_q]
  rw [← map_ofNat C 32, ← map_ofNat C 2, ← map_neg C, ← C_mul, ← C_mul]
  norm_num


/-- The point `P₊ = (1, -3/2, 0, 0, 0)`. -/
def Pplus : Fin 5 → ℚ := ![1, -3 / 2, 0, 0, 0]
/-- The point `P₋ = (-1, 3/2, 0, 0, 0)`. -/
def Pminus : Fin 5 → ℚ := ![-1, 3 / 2, 0, 0, 0]

/-- **`∇Ψ(P₊) = ∇Ψ(P₋) = (0, 0, -1/2, 0, 0)`.** -/
theorem grad_collision : gradMap Psi Pplus = gradMap Psi Pminus := by
  funext k
  fin_cases k <;>
    simp [gradMap, pderiv_Psi, A_y2, A_y3, A_y4, B_y2, B_y3, B_y4, A_x0, A_x1, B_x0, B_x1, A, F1,
      F0, Pplus, Pminus] <;> norm_num

theorem Pplus_ne_Pminus : Pplus ≠ Pminus := by
  intro h
  have := congrFun h 0
  norm_num [Pplus, Pminus] at this

/-- **The Hessian conjecture is false in five variables** (Meng–Yang, arXiv:2607.22198):
`Ψ` has constant Hessian determinant `128`, but its gradient map sends the two distinct
points `P₊`, `P₋` to the same point. -/
theorem not_hessianConjectureDim_five : ¬ HessianConjectureDim 5 := fun h =>
  Pplus_ne_Pminus (h Psi ⟨128, by norm_num, det_hess_Psi⟩ grad_collision)

/-- **The Hessian conjecture is false.** -/
theorem not_hessianConjecture : ¬ HessianConjecture := fun h =>
  not_hessianConjectureDim_five (h 5)

end OpenProblemsLab.Hessian
