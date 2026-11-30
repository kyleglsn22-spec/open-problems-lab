import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# SQ-1: the perfect-square conjecture in OEIS A320043 is false

OEIS A320043 (S. Spezia, 16 Dec 2018): `a(n) = ∑_{k=1}^{n} (n+1−k)²·k / gcd(n+1−k, k)³`.
Comment: "Conjecture: a(n) is not a perfect square except for n = 1, 6 and 96."

Disproof (W. Zhang and H. Ma, Nov 2026, who also gave the first Lean proof, linked from the OEIS
entry; write-up in S. Spezia's note on the entry): when `p = n + 1` is prime every gcd is 1, and
`a(p−1) = p²(p²−1)/12`; this is a square when `p² − 12 m² = 1`. The Pell solution
`p = 708158977`, `m = 204427888` has `p` prime, so `a(708158976) = (p·m)²`. This file is an
independent re-formalization.
-/

set_option maxRecDepth 1000000

namespace OpenProblemsLab.A320043

open Finset

/-- OEIS A320043, verbatim (the division is exact). -/
def a (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, (n + 1 - k) ^ 2 * k / (Nat.gcd (n + 1 - k) k) ^ 3

/-- The conjecture in the OEIS comment. -/
def SpeziaConjecture : Prop := ∀ n : ℕ, 1 ≤ n → IsSquare (a n) → n = 1 ∨ n = 6 ∨ n = 96

/-! ### Sanity checks against the OEIS data -/

theorem a_small : a 1 = 1 ∧ a 2 = 6 ∧ a 3 = 13 ∧ a 4 = 50 ∧ a 6 = 196 ∧ a 10 = 1210 := by
  decide

/-! ### Power sums -/

theorem sum_id (p : ℕ) : 2 * ∑ k ∈ range p, (k : ℤ) = p * (p - 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_sq (p : ℕ) : 6 * ∑ k ∈ range p, (k : ℤ) ^ 2 = (p - 1) * p * (2 * p - 1) := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem sum_cube (p : ℕ) : 4 * ∑ k ∈ range p, (k : ℤ) ^ 3 = p ^ 2 * (p - 1) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

/-- `12 ∑_{k<p} (p−k)² k = p² (p² − 1)`. -/
theorem key_sum (p : ℕ) : 12 * ∑ k ∈ range p, ((p : ℤ) - k) ^ 2 * k = p ^ 2 * (p ^ 2 - 1) := by
  have h : ∑ k ∈ range p, ((p : ℤ) - k) ^ 2 * k =
      (p : ℤ) ^ 2 * ∑ k ∈ range p, (k : ℤ) - 2 * p * ∑ k ∈ range p, (k : ℤ) ^ 2 +
        ∑ k ∈ range p, (k : ℤ) ^ 3 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro k _; ring
  rw [h]
  linear_combination (6 * (p : ℤ) ^ 2) * sum_id p - (4 * (p : ℤ)) * sum_sq p + 3 * sum_cube p

/-! ### The closed form for prime `n + 1` -/

theorem a_prime (n : ℕ) (hp : (n + 1).Prime) :
    12 * (a n : ℤ) = ((n : ℤ) + 1) ^ 2 * (((n : ℤ) + 1) ^ 2 - 1) := by
  have hterm : ∀ k ∈ Icc 1 n, (n + 1 - k) ^ 2 * k / (Nat.gcd (n + 1 - k) k) ^ 3 =
      (n + 1 - k) ^ 2 * k := by
    intro k hk
    rw [mem_Icc] at hk
    have hg : Nat.gcd (n + 1 - k) k = 1 := by
      rw [Nat.gcd_sub_self_left (by omega : k ≤ n + 1)]
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw [hg]; simp
  have hsum : (a n : ℤ) = ∑ k ∈ range (n + 1), (((n + 1 : ℕ) : ℤ) - k) ^ 2 * k := by
    rw [a, sum_congr rfl hterm, sum_range_succ', Nat.cast_sum]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    apply sum_congr (by simp) ; intro k hk
    rw [mem_range] at hk
    rw [show n + 1 - (1 + k) = n - k by omega]
    push_cast [Nat.cast_sub (show k ≤ n by omega)]
    ring
  rw [hsum, key_sum]; push_cast; ring

/-! ### The counterexample -/

theorem prime_p : Nat.Prime 708158977 := by norm_num

theorem pell : (708158977 : ℤ) ^ 2 - 12 * 204427888 ^ 2 = 1 := by norm_num

theorem a_value : a 708158976 = (708158977 * 204427888) ^ 2 := by
  have h := a_prime 708158976 prime_p
  have : (a 708158976 : ℤ) = ((708158977 * 204427888) ^ 2 : ℕ) := by
    push_cast
    norm_num at h ⊢
    omega
  exact_mod_cast this

theorem isSquare_a : IsSquare (a 708158976) :=
  ⟨708158977 * 204427888, by rw [a_value]; ring⟩

/-- The conjecture in OEIS A320043 is false. -/
theorem not_speziaConjecture : ¬ SpeziaConjecture := by
  intro h
  rcases h 708158976 (by norm_num) isSquare_a with h | h | h <;> norm_num at h

end OpenProblemsLab.A320043
