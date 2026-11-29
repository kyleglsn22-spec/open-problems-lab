import Mathlib

/-!
# FH-1: the Fasi–Higham positivity conjecture is false (Scardino)

The `[k/m]` Padé approximant to `exp z` at `0` has denominator
`q_{k,m}(z) = ∑_{j=0}^m (-1)^j C(m,j) (k+m-j)!/(k+m)! z^j`.
M. Fasi and N. J. Higham (SIAM J. Matrix Anal. Appl. 40 (2019), Conjecture 3.2) conjectured that,
for every `k ≥ 0` and every odd `m ≥ 1`, all Taylor coefficients of `1 / q_{k,m}(z)` at `0` are
positive. F. Scardino, arXiv:2610.39051 (v1, Theorem 8.5), found by exact rational arithmetic that
`c₃₈(66,5) < 0`, `c₃₇(44,7) < 0` and `c₄₂(45,9) < 0`. This file checks all three in Lean, plus
`c₄₁(42,9) < 0`, a counterexample with smaller `k` that we found.

Proof outline. For a coefficient sequence `a` with `a 0 = 1`, `recip a` computes the reciprocal
coefficients by the usual recurrence (memoised in a list, so the kernel can evaluate it), and
`inv_mk_eq` shows `(mk a)⁻¹ = mk (recip a)` in `ℚ⟦X⟧`. The three signs are then kernel
computations with exact rationals.
-/

namespace OpenProblemsLab.FasiHigham

open PowerSeries

/-- `ω_{k,m}(j) = C(m,j) (k+m-j)! / (k+m)!`. -/
def omega (k m j : ℕ) : ℚ := (m.choose j : ℚ) * ((k + m - j).factorial : ℚ) / ((k + m).factorial : ℚ)

/-- The Padé denominator `q_{k,m}(z) = ∑_{j=0}^m (-1)^j ω_{k,m}(j) z^j`, as a polynomial over `ℚ`. -/
noncomputable def padeDen (k m : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C ((-1) ^ j * omega k m j) * Polynomial.X ^ j

/-- **Fasi–Higham positivity conjecture** (2019, Conjecture 3.2): for all `k ≥ 0` and odd `m ≥ 1`,
every Taylor coefficient of `1 / q_{k,m}` at `0` is positive. In `ℚ⟦X⟧`, `1 / q` is the
power-series inverse `(q : ℚ⟦X⟧)⁻¹` (`q` has constant term `1`). -/
def FasiHighamConjecture : Prop :=
  ∀ k m : ℕ, Odd m → ∀ n : ℕ, 0 < coeff n ((padeDen k m : PowerSeries ℚ)⁻¹)

/-! ### Reciprocal coefficients by recurrence -/

/-- `recipList a n = [r n, r (n-1), …, r 0]`, where `r` are the coefficients of `(mk a)⁻¹`
when `a 0 = 1`: `r 0 = 1`, `r (n+1) = -∑_{i ≤ n} a (i+1) r (n-i)`. -/
def recipList (a : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let L := recipList a n
    (-((List.range (n + 1)).map (fun i => a (i + 1) * L.getD i 0)).sum) :: L

/-- The reciprocal coefficient sequence. -/
def recip (a : ℕ → ℚ) (n : ℕ) : ℚ := (recipList a n).headD 0

lemma recipList_length (a : ℕ → ℚ) (n : ℕ) : (recipList a n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [recipList, ih]

lemma recipList_getD (a : ℕ → ℚ) (n : ℕ) :
    ∀ i, i ≤ n → (recipList a n).getD i 0 = recip a (n - i) := by
  induction n with
  | zero => intro i hi; obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    intro i hi
    rcases i with _ | i
    · rfl
    · have : (recipList a (n + 1)).getD (i + 1) 0 = (recipList a n).getD i 0 := by
        simp [recipList]
      rw [this, ih i (by omega)]
      congr 1
      omega

lemma recip_zero (a : ℕ → ℚ) : recip a 0 = 1 := rfl

lemma recip_succ (a : ℕ → ℚ) (n : ℕ) :
    recip a (n + 1) = -∑ i ∈ Finset.range (n + 1), a (i + 1) * recip a (n - i) := by
  have h : recip a (n + 1) =
      -((List.range (n + 1)).map (fun i => a (i + 1) * (recipList a n).getD i 0)).sum := rfl
  rw [h]
  congr 1
  have e : ∀ (f : ℕ → ℚ) (N : ℕ), ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
    intro f N
    induction N with
    | zero => rfl
    | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  rw [e]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [recipList_getD a n i (by simp at hi; omega)]

/-- If `a 0 = 1`, the inverse of `mk a` in `ℚ⟦X⟧` is `mk (recip a)`. -/
theorem inv_mk_eq (a : ℕ → ℚ) (ha : a 0 = 1) : (mk a)⁻¹ = mk (recip a) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [ha]), mul_comm]
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (mk a) * coeff j (mk (recip a)))]
  rcases n with _ | n
  · simp [ha, recip_zero]
  · rw [Finset.sum_range_succ']
    simp only [coeff_mk, Nat.sub_zero, coeff_one, ha, one_mul, Nat.add_sub_add_right]
    rw [recip_succ]
    simp

/-- The coefficients of `q_{k,m}` as a computable sequence. -/
def padeCoeff (k m : ℕ) (j : ℕ) : ℚ := if j ≤ m then (-1) ^ j * omega k m j else 0

lemma padeDen_coe (k m : ℕ) : (padeDen k m : PowerSeries ℚ) = mk (padeCoeff k m) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_mk, padeDen, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [padeCoeff]

lemma padeCoeff_zero (k m : ℕ) : padeCoeff k m 0 = 1 := by
  simp [padeCoeff, omega, Nat.factorial_ne_zero]

/-- The Taylor coefficients of `1 / q_{k,m}` are `recip (padeCoeff k m)`. -/
theorem coeff_inv_padeDen (k m n : ℕ) :
    coeff n ((padeDen k m : PowerSeries ℚ)⁻¹) = recip (padeCoeff k m) n := by
  rw [padeDen_coe, inv_mk_eq _ (padeCoeff_zero k m), coeff_mk]

/-- `c₃₈(66, 5) < 0` (Scardino, Theorem 8.5). -/
theorem c38_66_5 : recip (padeCoeff 66 5) 38 < 0 := by decide +kernel

/-- `c₃₇(44, 7) < 0` (Scardino, Theorem 8.5). -/
theorem c37_44_7 : recip (padeCoeff 44 7) 37 < 0 := by decide +kernel

/-- `c₄₂(45, 9) < 0` (Scardino, Theorem 8.5). -/
theorem c42_45_9 : recip (padeCoeff 45 9) 42 < 0 := by decide +kernel

/-- `c₄₁(42, 9) < 0`: an extra counterexample (found by us) with smaller `k` than Scardino's
`(45, 9)`; a scan of all `k < 42` with `n ≤ 10(k+9)+100` found no negative coefficient for `m = 9`. -/
theorem c41_42_9 : recip (padeCoeff 42 9) 41 < 0 := by decide +kernel

/-- **The Fasi–Higham positivity conjecture is false.** -/
theorem not_fasiHighamConjecture : ¬ FasiHighamConjecture := by
  intro h
  have := h 66 5 (by decide) 38
  rw [coeff_inv_padeDen] at this
  exact absurd c38_66_5 (not_lt.mpr this.le)

end OpenProblemsLab.FasiHigham

