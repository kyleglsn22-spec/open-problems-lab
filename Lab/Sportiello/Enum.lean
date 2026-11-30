import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# A verified pruned enumerator for sums over tuples

`pcount ok g k acc` sums `g (acc ++ l)` over all lists `l` of length `k`, but only descends into
extensions `acc ++ [a]` with `ok acc a = true`. If `ok` is a necessary condition for `g ≠ 0`
on every prefix, this equals the full sum `∑ f : Fin n → α, g (List.ofFn f)` (`sum_ofFn_eq_pcount`).
The kernel can then evaluate the pruned sum quickly.
-/

namespace OpenProblemsLab.Sportiello

open Finset

variable {α : Type*} [Fintype α]

/-- The full sum over all extensions of `acc` by `k` more letters. -/
def plain (g : List α → ℕ) : ℕ → List α → ℕ
  | 0, acc => g acc
  | k + 1, acc => ∑ a : α, plain g k (acc ++ [a])

/-- The pruned sum: only extensions passing `ok` are explored. -/
def pcount (ok : List α → α → Bool) (g : List α → ℕ) : ℕ → List α → ℕ
  | 0, acc => g acc
  | k + 1, acc => ∑ a : α, if ok acc a then pcount ok g k (acc ++ [a]) else 0

theorem plain_eq_sum (g : List α → ℕ) :
    ∀ (k : ℕ) (acc : List α), plain g k acc = ∑ f : Fin k → α, g (acc ++ List.ofFn f)
  | 0, acc => by simp [plain]
  | k + 1, acc => by
    rw [plain, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [plain_eq_sum g k]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [List.ofFn_succ]

theorem plain_eq_zero (g : List α → ℕ) :
    ∀ (k : ℕ) (acc : List α), (∀ l, g (acc ++ l) = 0) → plain g k acc = 0
  | 0, acc, h => by simpa [plain] using h []
  | k + 1, acc, h => by
    rw [plain]
    refine Finset.sum_eq_zero fun a _ => plain_eq_zero g k _ fun l => ?_
    simpa using h (a :: l)

theorem pcount_eq_plain (ok : List α → α → Bool) (g : List α → ℕ)
    (H : ∀ acc a l, ok acc a = false → g (acc ++ a :: l) = 0) :
    ∀ (k : ℕ) (acc : List α), pcount ok g k acc = plain g k acc
  | 0, acc => rfl
  | k + 1, acc => by
    rw [pcount, plain]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hok : ok acc a = true
    · rw [if_pos hok, pcount_eq_plain ok g H k]
    · rw [if_neg hok, plain_eq_zero g k _ fun l => by simpa using H acc a l (by simpa using hok)]

/-- The main transfer lemma. -/
theorem sum_ofFn_eq_pcount (ok : List α → α → Bool) (g : List α → ℕ)
    (H : ∀ acc a l, ok acc a = false → g (acc ++ a :: l) = 0) (n : ℕ) :
    ∑ f : Fin n → α, g (List.ofFn f) = pcount ok g n [] := by
  rw [pcount_eq_plain ok g H, plain_eq_sum]; simp

end OpenProblemsLab.Sportiello
