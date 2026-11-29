import Mathlib

/-!
# Deaconescu's "half the elements have the same order" conjecture is false

Deaconescu (Kourovka Notebook, Problem 21.43): if, for a fixed positive integer `k`, at least half of the elements of
a finite group `G` have order `k`, then `G` is soluble.

McCulloch and Lee (arXiv 2602.19340, Prop. 2.3) disprove it with `A₅ × C₆ⁿ` for large `n` and `k = 6`. We check the
explicit group `G = S₅ × C₆³` (order `25920`): exactly `13482 ≥ 12960` of its elements have order exactly `6`, and `G`
is not soluble because it contains `S₅`. (The choice `S₅ × C₆³` is ours; it is the same mechanism: `66` of the `120`
elements of `S₅` have order dividing `6`.)
-/

namespace OpenProblemsLab.Deaconescu

open Equiv Finset

/-- Deaconescu's conjecture (exact order `k`). -/
def DeaconescuConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (k : ℕ), 0 < k →
    Fintype.card G ≤ 2 * (univ.filter fun g : G => orderOf g = k).card → Group.IsSolvable G

/-- `C₆³`, written multiplicatively. -/
abbrev C := Multiplicative (Fin 3 → ZMod 6)

/-- The counterexample `S₅ × C₆³`. -/
abbrev G := Perm (Fin 5) × C

lemma orderOf_eq_six {M : Type*} [Monoid M] (x : M) :
    orderOf x = 6 ↔ x ^ 6 = 1 ∧ x ^ 2 ≠ 1 ∧ x ^ 3 ≠ 1 := by
  rw [ne_eq, ne_eq, ← orderOf_dvd_iff_pow_eq_one (x := x) (n := 6), ← orderOf_dvd_iff_pow_eq_one (x := x) (n := 2),
    ← orderOf_dvd_iff_pow_eq_one (x := x) (n := 3)]
  constructor
  · intro h; rw [h]; decide
  · rintro ⟨h6, h2, h3⟩
    have := Nat.le_of_dvd (by norm_num) h6
    interval_cases h : orderOf x <;> simp_all

lemma c_pow_six : ∀ c : C, c ^ 6 = 1 := by decide +kernel

/-- Number of `c ∈ C₆³` with `(b₂ → c² ≠ 1)` and `(b₃ → c³ ≠ 1)`. -/
def f (b2 b3 : Bool) : ℕ :=
  (univ.filter fun c : C => (b2 = false ∨ c ^ 2 ≠ 1) ∧ (b3 = false ∨ c ^ 3 ≠ 1)).card

lemma f_ff : f false false = 216 := by decide +kernel
lemma f_tf : f true false = 208 := by decide +kernel
lemma f_ft : f false true = 189 := by decide +kernel
lemma f_tt : f true true = 182 := by decide +kernel

/-- The number of `c` with `(a, c)` of order `6`, as a function of `a` alone. -/
def h (a : Perm (Fin 5)) : ℕ :=
  if a ^ 6 = 1 then
    (if a ^ 2 = 1 then (if a ^ 3 = 1 then 182 else 208) else (if a ^ 3 = 1 then 189 else 216))
  else 0

lemma sum_h : ∑ a : Perm (Fin 5), h a = 13482 := by decide +kernel

lemma inner_count (a : Perm (Fin 5)) :
    (univ.filter fun c : C => orderOf ((a, c) : G) = 6).card = h a := by
  simp only [orderOf_eq_six, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_one, Prod.snd_one,
    c_pow_six, and_true]
  unfold h
  by_cases h6 : a ^ 6 = 1
  · simp only [h6, true_and, if_true]
    by_cases h2 : a ^ 2 = 1 <;> by_cases h3 : a ^ 3 = 1
    · simpa [h2, h3, f] using f_tt
    · simpa [h2, h3, f] using f_tf
    · simpa [h2, h3, f] using f_ft
    · simp [h2, h3]
  · simp [h6]

lemma count_order_six : (univ.filter fun g : G => orderOf g = 6).card = 13482 := by
  rw [← sum_h, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← inner_count, card_filter]

lemma card_G : Fintype.card G = 25920 := by
  simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_multiplicative, Nat.factorial]

lemma not_isSolvable_G : ¬ Group.IsSolvable G := by
  intro hG
  exact Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_isSolvable_injective (f := MonoidHom.inl (Perm (Fin 5)) C)
      fun a b hab => (Prod.ext_iff.1 hab).1)

/-- **Deaconescu's conjecture is false**: in `S₅ × C₆³`, `13482` of the `25920` elements have order `6`, yet the
group is not soluble. -/
theorem not_deaconescuConjecture : ¬ DeaconescuConjecture := by
  intro hc
  exact not_isSolvable_G (hc G 6 (by norm_num) (by rw [card_G, count_order_six]; norm_num))

end OpenProblemsLab.Deaconescu
