import Mathlib

/-!
# KR-1: Karp's Conjecture 6 on Toeplitz determinants of rising factorial series is false

For a finite real sequence `f = (f_0, …, f_N)` let `F(x, z) = ∑_k f_k (x)_k z^k / k!`, where
`(x)_k = x (x+1) ⋯ (x+k-1)`, and `D_r(x, z) = det [F(x + j - i, z)]_{i,j=0}^{r-1}`. Karp
(arXiv:1203.1482, §4, Conjecture 6) conjectured: if `(f_0, …, f_n)` is a Pólya frequency sequence
(`PF_∞`), then every zero of `P_n^{(r)}(x) = n! [z^n] D_r(x, z)` is real and negative, for every `r ≥ 2`.
(The factor `n!` does not affect the zeros.)

The conjecture was first disproved by Kielhorn (zenodo 10.5281/zenodo.21892106, Aug 2026, with
`f_k = C(11, k)`, `r = 3`, `n = 11`). We check the smaller example of Koide (figshare
10.6084/m9.figshare.34592265, Oct 2026, Theorem 1), with `r = 3`,
`n = 9` and `∑ f_k z^k = (1+z)^6 (1+18z)^3`: then `P_9^{(3)}(x) = 1451520 (x+2) q(x)` where
`q(x) = 68941398643 x² + 219138244189 x + 174175550276` has discriminant `-10054115528626434151 < 0`.

We prove that identity (`P_eq`, by expanding the 3 × 3 determinant and the coefficient of `z^9`),
exhibit an explicit nonreal root of `q`, and conclude `not_karpConjecture`.

The `PF_∞` hypothesis is stated in its classical equivalent form for finite nonnegative sequences
(Aissen–Schoenberg–Whitney–Edrei): the generating polynomial is `c ∏ (1 + a_i z)` with `c > 0`,
`a_i ≥ 0` (this also forces `f_0 = c > 0`, a harmless extra restriction; every such sequence is `PF_∞`). This is also how Karp's numerical evidence was produced. We further assume the input is
nonnegative and supported on `0..n`, and that `P_n^{(r)}` is not identically zero; all of this only
weakens the conjecture.
-/

namespace OpenProblemsLab.Karp

open Polynomial Finset

/-- The rising factorial `(x)_k = x (x+1) ⋯ (x+k-1)`. -/
def asc (x : ℂ) (k : ℕ) : ℂ := ∏ j ∈ range k, (x + j)

/-- `F(x, z) = ∑_{k ≤ N} f_k (x)_k z^k / k!` as a polynomial in `z`, for fixed complex `x`. -/
noncomputable def F (f : ℕ → ℝ) (N : ℕ) (x : ℂ) : ℂ[X] :=
  ∑ k ∈ range (N + 1), C ((f k : ℂ) * asc x k / (k.factorial : ℂ)) * X ^ k

/-- `D_r(x, z) = det [F(x + j - i, z)]_{i,j=0}^{r-1}`. -/
noncomputable def D (f : ℕ → ℝ) (N r : ℕ) (x : ℂ) : ℂ[X] :=
  Matrix.det (Matrix.of fun i j : Fin r => F f N (x + (j : ℂ) - (i : ℂ)))

/-- Karp's coefficient polynomial `P_n^{(r)}(x) = n! [z^n] D_r(x, z)`, as a function of `x`. -/
noncomputable def P (f : ℕ → ℝ) (N r n : ℕ) (x : ℂ) : ℂ :=
  (n.factorial : ℂ) * (D f N r x).coeff n

theorem coeff_F (f : ℕ → ℝ) (N : ℕ) (x : ℂ) (m : ℕ) :
    (F f N x).coeff m = if m < N + 1 then (f m : ℂ) * asc x m / (m.factorial : ℂ) else 0 := by
  simp only [F, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]


/-- The input: coefficients of `(1+z)^6 (1+18z)^3`. -/
def f : ℕ → ℝ := fun k =>
  if k = 0 then 1 else if k = 1 then 60 else if k = 2 then 1311 else if k = 3 then 12494
  else if k = 4 then 50667 else if k = 5 then 107736 else if k = 6 then 131545
  else if k = 7 then 93366 else if k = 8 then 35964 else if k = 9 then 5832 else 0

theorem coeff_mul3 (A B E : ℂ[X]) (n : ℕ) :
    (A * B * E).coeff n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
      A.coeff q.1 * B.coeff q.2 * E.coeff p.2 := by
  rw [coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_mul, Finset.sum_mul]

set_option maxHeartbeats 4000000 in
theorem P_eq (x : ℂ) : P f 9 3 9 x = 1451520 * (x + 2) *
    (68941398643 * x ^ 2 + 219138244189 * x + 174175550276) := by
  simp only [P, D, Matrix.det_fin_three, Matrix.of_apply, coeff_sub, coeff_add, coeff_mul3,
    coeff_F]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    zero_add]
  norm_num [f, asc, Finset.prod_range_succ, Nat.factorial]
  ring

/-- The generating polynomial `∑_{k ≤ n} f_k z^k` of `(f_0, …, f_n)` has only real, nonpositive zeros:
it equals `c ∏ (1 + a_i z)` with `c > 0` and all `a_i ≥ 0`. -/
def RealRootedNonpos (f : ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ a : List ℝ, (∀ t ∈ a, 0 ≤ t) ∧
    ∀ z : ℝ, ∑ k ∈ range (n + 1), f k * z ^ k = c * (a.map fun t => 1 + t * z).prod

/-- **Karp's Conjecture 6** (2012), in the real-rootedness form: for every `r ≥ 2`, if the finite
nonnegative input `(f_0, …, f_n)` has a generating polynomial with only real nonpositive zeros (for
finite nonnegative sequences this is equivalent to being `PF_∞`), then every zero of the nonzero
polynomial `P_n^{(r)}` is real and negative. -/
def KarpConjecture : Prop :=
  ∀ (r n : ℕ) (f : ℕ → ℝ), 2 ≤ r → (∀ k, 0 ≤ f k) → (∀ k, n < k → f k = 0) →
    RealRootedNonpos f n → (∃ y : ℂ, P f n r n y ≠ 0) →
    ∀ x : ℂ, P f n r n x = 0 → x.im = 0 ∧ x.re < 0

theorem f_nonneg : ∀ k, 0 ≤ f k := by
  intro k; unfold f; split_ifs <;> norm_num

theorem f_support : ∀ k, 9 < k → f k = 0 := by
  intro k hk; unfold f; split_ifs <;> first | omega | rfl

theorem f_realRooted : RealRootedNonpos f 9 :=
  ⟨1, one_pos, [1, 1, 1, 1, 1, 1, 18, 18, 18], by norm_num, fun z => by
    simp [Finset.sum_range_succ, f]; ring⟩

/-- The discriminant of `q` is `-10054115528626434151`, so `q` has a nonreal root. -/
theorem exists_nonreal_root : ∃ x : ℂ,
    68941398643 * x ^ 2 + 219138244189 * x + 174175550276 = 0 ∧ x.im ≠ 0 := by
  set s : ℝ := Real.sqrt 10054115528626434151 with hs_def
  have hs : s ^ 2 = 10054115528626434151 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨(-219138244189 + s * Complex.I) / (2 * 68941398643), ?_, ?_⟩
  · have hsC : (s : ℂ) ^ 2 = 10054115528626434151 := by exact_mod_cast hs
    field_simp
    linear_combination Complex.I ^ 2 * hsC + 10054115528626434151 * Complex.I_sq
  · simp only [Complex.div_im]
    norm_num
    positivity

/-- **KR-1.** Karp's Conjecture 6 is false (Koide 2026): for the `PF_∞` input with generating
polynomial `(1+z)^6 (1+18z)^3`, `P_9^{(3)}(x) = 1451520 (x+2) q(x)` with `disc q < 0`. -/
theorem not_karpConjecture : ¬ KarpConjecture := by
  intro h
  obtain ⟨x, hx, him⟩ := exists_nonreal_root
  have hP0 : P f 9 3 9 0 ≠ 0 := by rw [P_eq]; norm_num
  have := h 3 9 f (by norm_num) f_nonneg f_support f_realRooted ⟨0, hP0⟩ x
    (by rw [P_eq, hx, mul_zero])
  exact him this.1

end OpenProblemsLab.Karp
