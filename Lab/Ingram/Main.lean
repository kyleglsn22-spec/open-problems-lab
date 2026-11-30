import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.CharZero.Infinite

/-!
# Ingram's Conjecture 4 on rational periodic points of Hénon maps

P. Ingram, §11 of *Open problems on Hénon maps* (Arnold Math. J. 10 (2024)), Conjecture 4: for all
but finitely many `δ ∈ ℚ`, every `ℚ`-rational periodic point of every map
`f_{c,δ}(x, y) = (y, y² + c - δx)` with `c ∈ ℚ` has period dividing `2`.

A. Ferudun (zenodo 10.5281/zenodo.23445974, eulersolve AMR-152-0049, Theorem 1.1(a),(b)) shows the
printed statement fails for every `δ`:
* for `δ ≠ 1`, with `t = (1 - δ)/4` and `c = -(29δ² - 38δ + 29)/16`, the point
  `(-1/2 + 7t, -1/2 + t)` has period `3`;
* for `δ = 1` and `μ ≠ 0`, with `c = -1 - (μ - 1/2)²`, the point `(-1/2 - μ, -1/2 + μ)` has period `3`.

A point `P` has period dividing `2` exactly when `f²(P) = P`. We refute three readings that
Ferudun lists (§1.1): (R1) finitely many exceptional `δ` (the literal one); (R3) finitely many
exceptional pairs `(c, δ)`; and (R2) in its "for every `δ`" form, finitely many exceptional `c` (refuted at
`δ = 1`). The weaker form of (R2), "for all but finitely many `δ`", is not covered here.
-/

namespace OpenProblemsLab.Ingram

/-- The quadratic Hénon map `f_{c,δ}(x, y) = (y, y² + c - δx)`. -/
def f (c δ : ℚ) (P : ℚ × ℚ) : ℚ × ℚ := (P.2, P.2 ^ 2 + c - δ * P.1)

/-- Every rational periodic point of `f_{c,δ}` has period dividing `2`. -/
def AllPeriodsDivideTwo (c δ : ℚ) : Prop :=
  ∀ (P : ℚ × ℚ) (n : ℕ), 1 ≤ n → (f c δ)^[n] P = P → (f c δ)^[2] P = P

/-- Ingram's Conjecture 4, literal reading (R1): finitely many exceptional `δ`. -/
def IngramConjecture : Prop :=
  ∃ S : Finset ℚ, ∀ δ ∉ S, ∀ c : ℚ, AllPeriodsDivideTwo c δ

/-- Reading (R3): finitely many exceptional pairs `(c, δ)`. -/
def IngramConjecturePairs : Prop :=
  ∃ S : Finset (ℚ × ℚ), ∀ c δ : ℚ, (c, δ) ∉ S → AllPeriodsDivideTwo c δ

/-- Reading (R2): for every `δ`, finitely many exceptional `c`. -/
def IngramConjecturePerDelta : Prop :=
  ∀ δ : ℚ, ∃ S : Finset ℚ, ∀ c ∉ S, AllPeriodsDivideTwo c δ

theorem f3 (c δ : ℚ) (P : ℚ × ℚ) : (f c δ)^[3] P = f c δ (f c δ (f c δ P)) := rfl
theorem f2 (c δ : ℚ) (P : ℚ × ℚ) : (f c δ)^[2] P = f c δ (f c δ P) := rfl

/-- Ferudun, Theorem 1.1(a): a rational 3-cycle for every `δ ≠ 1`. -/
theorem cycle_of_ne_one (δ : ℚ) (hδ : δ ≠ 1) :
    ¬ AllPeriodsDivideTwo (-(29 * δ ^ 2 - 38 * δ + 29) / 16) δ := by
  intro h
  set t : ℚ := (1 - δ) / 4 with ht
  have hδt : δ = 1 - 4 * t := by rw [ht]; ring
  have ht0 : t ≠ 0 := by
    intro h0; apply hδ; rw [hδt, h0]; ring
  have hc : -(29 * δ ^ 2 - 38 * δ + 29) / 16 = -(29 * (1 - 4 * t) ^ 2 - 38 * (1 - 4 * t) + 29) / 16 := by
    rw [hδt]
  have key := h (-1/2 + 7 * t, -1/2 + t) 3 (by norm_num) (by
    rw [f3, hc, hδt]; simp only [f, Prod.mk.injEq]; constructor <;> ring)
  rw [f2, hc, hδt] at key
  simp only [f, Prod.mk.injEq] at key
  apply ht0
  linarith [key.1]

/-- Ferudun, Theorem 1.1(b): for `δ = 1` and `μ ≠ 0`, a rational 3-cycle. -/
theorem cycle_one (μ : ℚ) (hμ : μ ≠ 0) : ¬ AllPeriodsDivideTwo (-1 - (μ - 1/2) ^ 2) 1 := by
  intro h
  have key := h (-1/2 - μ, -1/2 + μ) 3 (by norm_num) (by
    rw [f3]; simp only [f, Prod.mk.injEq]; constructor <;> ring)
  rw [f2] at key
  simp only [f, Prod.mk.injEq] at key
  apply hμ
  nlinarith [key.1]

/-- **Ingram's Conjecture 4 (literal reading) is false.** -/
theorem not_ingramConjecture : ¬ IngramConjecture := by
  rintro ⟨S, hS⟩
  obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset (insert 1 S)
  rw [Finset.mem_insert, not_or] at hδ
  exact cycle_of_ne_one δ hδ.1 (hS δ hδ.2 _)

/-- The reading with finitely many exceptional pairs `(c, δ)` is false. -/
theorem not_ingramConjecturePairs : ¬ IngramConjecturePairs := by
  rintro ⟨S, hS⟩
  exact not_ingramConjecture ⟨S.image Prod.snd, fun δ hδ c => hS c δ fun h =>
    hδ (Finset.mem_image.mpr ⟨(c, δ), h, rfl⟩)⟩

/-- The per-`δ` reading is false already at `δ = 1`: infinitely many `c` give a 3-cycle. -/
theorem not_ingramConjecturePerDelta : ¬ IngramConjecturePerDelta := by
  intro h
  obtain ⟨S, hS⟩ := h 1
  let g : ℕ → ℚ := fun m => -1 - ((m : ℚ) + 1 - 1/2) ^ 2
  have hg : Function.Injective g := by
    intro a b hab
    simp only [g] at hab
    have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    have : (a : ℚ) = b := by nlinarith
    exact_mod_cast this
  obtain ⟨c, hcS, hcg⟩ : ∃ c ∉ S, c ∈ Set.range g :=
    ((Set.infinite_range_of_injective hg).exists_notMem_finset S).imp fun c h => ⟨h.2, h.1⟩
  obtain ⟨m, rfl⟩ := hcg
  exact cycle_one ((m : ℚ) + 1) (by positivity) (hS _ hcS)

end OpenProblemsLab.Ingram
