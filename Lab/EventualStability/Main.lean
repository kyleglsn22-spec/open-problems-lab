import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# The eventual stability conjecture of Jones and Levy is false (claim ES-1)

R. Jones and A. Levy, *Eventually stable rational functions*, Int. J. Number Theory 13 (2017),
arXiv:1603.00673v2, Definition 1.1 and Conjecture 1.2(1): for a number field `K`, `φ ∈ K(z)` of
degree `d ≥ 2` and `α ∈ P¹(K)` not periodic under `φ`, the pair `(φ, α)` is *eventually stable*:
writing `φⁿ = fₙ / gₙ` in lowest terms, the number of irreducible factors of `fₙ - α gₙ` in `K[z]`,
counted with multiplicity, is bounded independently of `n`.

T. J. Tucker and Z. Zhu (arXiv:2610.28688v1, Theorem 1.2) observe that `K = ℚ`, `φ = z⁶`,
`α = -1` is a counterexample: `-1 ↦ 1 ↦ 1`, so `-1` is not periodic, while
`z^(6ⁿ) + 1 = ∏_{j=0}^{n} Φ_{2^{n+1} 3^j}(z)` has `n + 1` irreducible factors over `ℚ`.

Formal statement. We state the special case `K = ℚ`, `φ` a polynomial, `α ∈ ℚ` finite
(`JonesLevyPolyQ`). There `gₙ = 1` and `fₙ` is the `n`-fold composite of `φ`. The special case is
weaker than Conjecture 1.2(1), so refuting it refutes the conjecture. Factors are counted with
multiplicity as the cardinality of `normalizedFactors` in `ℚ[X]`.

We prove the lower bound `n + 1 ≤ #factors(z^(6ⁿ) + 1)`, which is all the refutation needs: the
divisors `2^{n+1} 3^j` (`j ≤ n`) of `2·6ⁿ` do not divide `6ⁿ`, and
`z^N + 1 = ∏_{d ∣ 2N, d ∤ N} Φ_d` with each `Φ_d` irreducible over `ℚ`.
-/

namespace OpenProblemsLab.EventualStability

open Polynomial UniqueFactorizationMonoid

/-- The `n`-th iterate of a polynomial map, as a polynomial: `φ ∘ ⋯ ∘ φ`. -/
noncomputable def iter (φ : ℚ[X]) (n : ℕ) : ℚ[X] := (fun p => φ.comp p)^[n] X

/-- Number of irreducible factors in `ℚ[X]`, counted with multiplicity. -/
noncomputable def numFactors (p : ℚ[X]) : ℕ := (normalizedFactors p).card

/-- `α` is periodic under `φ`. -/
def IsPeriodic (φ : ℚ[X]) (α : ℚ) : Prop :=
  ∃ r, 1 ≤ r ∧ (iter φ r).eval α = α

/-- `(φ, α)` is eventually stable over `ℚ` (Jones–Levy, Definition 1.1, for polynomial `φ` and finite
`α`, where `gₙ = 1`). -/
def EventuallyStable (φ : ℚ[X]) (α : ℚ) : Prop :=
  ∃ B : ℕ, ∀ n, numFactors (iter φ n - C α) ≤ B

/-- **Jones–Levy, Conjecture 1.2(1)**, in the special case `K = ℚ`, `φ ∈ ℚ[z]`, `α ∈ ℚ`. -/
def JonesLevyPolyQ : Prop :=
  ∀ (φ : ℚ[X]) (α : ℚ), 2 ≤ φ.natDegree → ¬ IsPeriodic φ α → EventuallyStable φ α

/-! ## The example `φ = z⁶`, `α = -1` -/

theorem iter_X_pow (n : ℕ) : iter (X ^ 6) n = X ^ (6 ^ n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    rw [iter, Function.iterate_succ_apply', ← iter, ih, X_pow_comp, ← pow_mul, pow_succ]

theorem not_periodic : ¬ IsPeriodic (X ^ 6) (-1) := by
  rintro ⟨r, hr, h⟩
  rw [iter_X_pow, eval_pow, eval_X] at h
  have : (-1 : ℚ) ^ 6 ^ r = 1 := by
    rw [show (6 : ℕ) ^ r = 2 * (3 * 6 ^ (r - 1)) by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      simp [pow_succ]; ring]
    rw [pow_mul]; norm_num
  rw [this] at h
  norm_num at h

/-- `z^N + 1 = ∏_{d ∣ 2N, d ∤ N} Φ_d`. -/
theorem X_pow_add_one_eq (N : ℕ) (hN : 0 < N) :
    (X ^ N + 1 : ℚ[X]) =
      ∏ d ∈ (Nat.divisors (2 * N)).filter (fun d => ¬ d ∣ N), cyclotomic d ℚ := by
  have h2N := prod_cyclotomic_eq_X_pow_sub_one (show 0 < 2 * N by omega) ℚ
  have hN' := prod_cyclotomic_eq_X_pow_sub_one hN ℚ
  have hsplit : Nat.divisors (2 * N) =
      (Nat.divisors (2 * N)).filter (fun d => d ∣ N) ∪
        (Nat.divisors (2 * N)).filter (fun d => ¬ d ∣ N) :=
    (Finset.filter_union_filter_not_eq (fun d => d ∣ N) _).symm
  have hfilt : (Nat.divisors (2 * N)).filter (fun d => d ∣ N) = Nat.divisors N := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩; exact ⟨⟨dvd_mul_of_dvd_right h 2, by omega⟩, h⟩
  rw [hsplit, Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _), hfilt, hN'] at h2N
  have hne : (X ^ N - 1 : ℚ[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hN (1 : ℚ)
  have key : (X ^ N - 1 : ℚ[X]) * (X ^ N + 1) = X ^ (2 * N) - 1 := by ring
  exact (mul_left_cancel₀ hne (key.trans h2N.symm))

theorem numFactors_prod_cyclotomic (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d) :
    numFactors (∏ d ∈ S, cyclotomic d ℚ) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [numFactors]
  | insert a S ha ih =>
    have ha0 : 0 < a := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ d ∈ S, 0 < d := fun d hd => hS d (Finset.mem_insert_of_mem hd)
    rw [Finset.prod_insert ha, numFactors, normalizedFactors_mul (cyclotomic_ne_zero a ℚ)
      (Finset.prod_ne_zero_iff.mpr fun d _ => cyclotomic_ne_zero d ℚ), Multiset.card_add,
      normalizedFactors_irreducible (cyclotomic.irreducible_rat ha0), Multiset.card_singleton,
      ← numFactors, ih hS', Finset.card_insert_of_notMem ha]
    ring

/-- `n + 1` divisors of `2·6ⁿ` that do not divide `6ⁿ`: `2^{n+1} 3^j`, `j ≤ n`. -/
theorem card_bad_divisors (n : ℕ) :
    n + 1 ≤ ((Nat.divisors (2 * 6 ^ n)).filter (fun d => ¬ d ∣ 6 ^ n)).card := by
  have hinj : Function.Injective fun j : ℕ => 2 ^ (n + 1) * 3 ^ j := by
    intro a b h
    have := Nat.eq_of_mul_eq_mul_left (by positivity) h
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) this
  have hsub : (Finset.range (n + 1)).image (fun j => 2 ^ (n + 1) * 3 ^ j) ⊆
      (Nat.divisors (2 * 6 ^ n)).filter (fun d => ¬ d ∣ 6 ^ n) := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hj : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h6 : (6 : ℕ) ^ n = 2 ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, by positivity⟩, ?_⟩
    · rw [h6, pow_succ]
      exact ⟨3 ^ (n - j), by rw [← Nat.pow_sub_mul_pow 3 hj]; ring⟩
    · intro h
      have h2 : 2 ^ (n + 1) ∣ 2 ^ n * 3 ^ n := h6 ▸ (Dvd.intro _ rfl).trans h
      have hc : Nat.Coprime (2 ^ (n + 1)) (3 ^ n) := by
        apply Nat.Coprime.pow; norm_num
      have := Nat.le_of_dvd (by positivity) (hc.dvd_of_dvd_mul_right h2)
      have := Nat.pow_lt_pow_right (show 1 < 2 by norm_num) (Nat.lt_succ_self n)
      omega
  calc n + 1 = ((Finset.range (n + 1)).image (fun j => 2 ^ (n + 1) * 3 ^ j)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- `z^(6ⁿ) + 1` has at least `n + 1` irreducible factors over `ℚ`. -/
theorem numFactors_ge (n : ℕ) : n + 1 ≤ numFactors (iter (X ^ 6) n - C (-1)) := by
  rw [iter_X_pow, C_neg, C_1, sub_neg_eq_add,
    X_pow_add_one_eq _ (by positivity), numFactors_prod_cyclotomic]
  · exact card_bad_divisors n
  · intro d hd
    exact Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1

theorem not_eventuallyStable : ¬ EventuallyStable (X ^ 6) (-1) := by
  rintro ⟨B, hB⟩
  have := (numFactors_ge B).trans (hB B)
  omega

/-- **The Jones–Levy eventual stability conjecture (number field case) is false.** -/
theorem not_jonesLevyPolyQ : ¬ JonesLevyPolyQ := fun h =>
  not_eventuallyStable (h _ _ (by rw [natDegree_X_pow]; norm_num) not_periodic)

end OpenProblemsLab.EventualStability
