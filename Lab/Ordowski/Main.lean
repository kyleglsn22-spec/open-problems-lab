import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Ordowski's conjecture on OEIS A371303 is false (claim OR-1)

Put `d_m = 2^(2^m)` and let `S` be the set of integers `k > 2` such that `k - d_m` and `k + d_m`
are both prime for every `m ≥ 0` with `d_m < k`. T. Ordowski (OEIS A371303, 18 March 2024)
conjectured `S = {9, 15, 195}`.

T. Newton (zenodo 10.5281/zenodo.24380486, November 2026, Theorem 1) lists the elements of `S`
below `2^36`; the least counterexample is `k = 275105655`. Here `d_m < k` exactly for `m ≤ 4`
(`d_5 = 2^32 > k`), and the ten numbers `k ± 2, k ± 4, k ± 16, k ± 256, k ± 65536` are prime.
We check this, with primality certified by Mathlib's `norm_num` prime extension.

We also check that `9`, `15` and `195` are in `S` (so the conjecture's three listed members are
right; it is the "only" that fails).
-/

set_option maxRecDepth 1000000

namespace OpenProblemsLab.Ordowski

/-- `k ∈ S`: `k > 2` and `k ± 2^(2^m)` are prime whenever `2^(2^m) < k`. -/
def InS (k : ℕ) : Prop :=
  2 < k ∧ ∀ m : ℕ, 2 ^ 2 ^ m < k → (k - 2 ^ 2 ^ m).Prime ∧ (k + 2 ^ 2 ^ m).Prime

/-- **Ordowski's conjecture** (OEIS A371303): `S = {9, 15, 195}`. -/
def OrdowskiConjecture : Prop :=
  ∀ k : ℕ, InS k ↔ k = 9 ∨ k = 15 ∨ k = 195

/-- For `m ≥ 5`, `2^(2^m) ≥ 2^32`. -/
theorem big (m : ℕ) (hm : 5 ≤ m) : 2 ^ 32 ≤ 2 ^ 2 ^ m :=
  Nat.pow_le_pow_right (by norm_num)
    ((show 32 = 2 ^ 5 by rfl) ▸ Nat.pow_le_pow_right (by norm_num) hm)

/-- A sufficient condition for `k ∈ S` when `k ≤ 2^32`: the five pairs `m = 0, …, 4`. -/
theorem inS_of (k : ℕ) (hk : 2 < k) (hk32 : k ≤ 2 ^ 32)
    (h : ∀ m : ℕ, m < 5 → 2 ^ 2 ^ m < k → (k - 2 ^ 2 ^ m).Prime ∧ (k + 2 ^ 2 ^ m).Prime) :
    InS k := by
  refine ⟨hk, fun m hm => ?_⟩
  by_cases h5 : m < 5
  · exact h m h5 hm
  · have := big m (by omega)
    omega

theorem inS_275105655 : InS 275105655 := by
  apply inS_of _ (by norm_num) (by norm_num)
  intro m hm _
  interval_cases m
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

/-- **Ordowski's conjecture is false**: `275105655 ∈ S`. -/
theorem not_ordowskiConjecture : ¬ OrdowskiConjecture := fun h => by
  have := (h 275105655).mp inS_275105655
  omega

/-- The three listed members are in `S`. -/
theorem inS_9_15_195 : InS 9 ∧ InS 15 ∧ InS 195 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply inS_of _ (by norm_num) (by norm_num)
    intro m hm hlt
    interval_cases m <;> first | (norm_num at hlt; done) | norm_num

end OpenProblemsLab.Ordowski
