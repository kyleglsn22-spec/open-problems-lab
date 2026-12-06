import Lab.Erdos757.UpperBound
import Lab.Erdos757.FiveNinths
import Lab.Erdos757.Unconditional
import Lab.Erdos757.LowerBoundK
import Lab.Erdos757.LowerBoundW
import Lab.Erdos757.ConjectureA
import Lab.BoxFree.Cube12
import Lab.BoxFree.Cube14
import Lab.BoxFree.Cube16
import Lab.BoxFree.Doubling
import Lab.BoxFree.NoAffine10
import Lab.BoxFree.NoAffine9
import Lab.Erdos840.Bridge


/-!
# Headline statements (read this file first)

This file restates the lab's main results in one place, so a reader can check *what* is proved
without reading the proofs. Every statement below is written out in full and is closed by a
one-line reference to the proof elsewhere in `Lab/`. If a proof changed its statement, this file
would stop compiling.

Where a statement uses a definition from DeepMind's `formal-conjectures` (pinned in
`lakefile.toml`), it is the community-reviewed definition, not ours. Our own definitions are
restated here by `Iff.rfl` so their meaning is visible.

CI checks that every theorem here uses only the standard axioms `propext`, `Classical.choice`
and `Quot.sound` (`scripts/Axioms.lean`), and replays every module with `leanchecker`.

Credit for the mathematics is in the ledger (`ledger/`) and `ACHIEVEMENTS.md`; some results
below are Lean proofs of constructions published by others.
-/

open scoped Pointwise

namespace OpenProblemsLab.Spec

/- ## Erdős Problem #757

`Erdos757.IsAdmissible c` (from `formal-conjectures`): every finite set `A` of reals in which
every 4-element subset determines at least five positive differences has a Sidon subset of size
at least `c · |A|`. The problem asks for the supremum of such `c`. -/

/-- The upstream definition, unfolded. -/
example (c : ℝ) : Erdos757.IsAdmissible c ↔ ∀ {A : Set ℝ}, A.Finite →
    (∀ B ⊆ A, B.ncard = 4 → 11 ≤ (B - B).ncard) →
      ∃ S ⊆ A, IsSidon S ∧ c * A.ncard ≤ (S.ncard : ℝ) :=
  Iff.rfl

/-- Lower bound: `17/32 ≤ sup`. -/
theorem erdos757_lower :
    (17 / 32 : ℝ) ≤ sSup {c : ℝ | Erdos757.IsAdmissible c} :=
  OpenProblemsLab.E757.LowerBoundW.lb_le_sSup

/-- The earlier lower bound `9001/17000 ≤ sup` (weights `4009/3990/983`), kept as recorded. -/
theorem erdos757_lower_9001 :
    (9001 / 17000 : ℝ) ≤ sSup {c : ℝ | Erdos757.IsAdmissible c} :=
  OpenProblemsLab.E757.LowerBoundK.nine001_le_sSup

/-- Upper bound: `sup ≤ 5/9` (Lean proof of a self-similar construction). -/
theorem erdos757_upper :
    sSup {c : ℝ | Erdos757.IsAdmissible c} ≤ 5 / 9 :=
  OpenProblemsLab.E757.FiveNinths.sSup_le_five_ninths

/-- The upstream `formal-conjectures` statement `erdos_757.variants.lowerBound`, with its exact
type: `1/2 < sup`. -/
theorem erdos757_variants_lowerBound {A : Set ℝ} :
    1 / (2 : ℝ) < sSup {c | Erdos757.IsAdmissible c} :=
  OpenProblemsLab.E757.LowerBoundK.erdos_757_lowerBound (_A := A)

/-- The upstream `formal-conjectures` statement `erdos_757.variants.upperBound`: `sup < 3/5`. -/
theorem erdos757_variants_upperBound {A : Set ℝ} :
    sSup {c | Erdos757.IsAdmissible c} < 3 / (5 : ℝ) :=
  OpenProblemsLab.E757.erdos_757_upperBound (_A := A)

/-- Both wrappers have exactly the upstream types. -/
example : type_of% @Erdos757.erdos_757.variants.lowerBound := @erdos757_variants_lowerBound
example : type_of% @Erdos757.erdos_757.variants.upperBound := @erdos757_variants_upperBound

/-- Conditional: our hypergraph Conjecture A would settle the problem, `sup = 5/9`.
(Conjecture A is an open hypothesis, not proved here.) -/
theorem erdos757_eq_five_ninths_of_conjectureA (hA : OpenProblemsLab.E757.ConjA.ConjectureA) :
    sSup {c : ℝ | Erdos757.IsAdmissible c} = 5 / 9 :=
  OpenProblemsLab.E757.ConjA.sSup_eq_five_ninths_of_conjectureA hA

/- ## Box-free colourings of the cube (Alm–Miller, Problem 1)

A 2-colouring `c` of the grid `[n]³` is *box-free* if no box (two distinct values in each
coordinate, eight corners) has all eight corners the same colour. -/

open OpenProblemsLab.BoxFree in
/-- Our definition of box-free, unfolded. -/
example {n : Nat} (c : Fin n → Fin n → Fin n → Bool) :
    BoxFree c ↔ ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin n, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ →
      ¬ ∃ b : Bool, ∀ x y z : Fin n, (x = x₁ ∨ x = x₂) → (y = y₁ ∨ y = y₂) →
        (z = z₁ ∨ z = z₂) → c x y z = b :=
  Iff.rfl

/-- A box-free colouring of `[12]³` exists. -/
theorem boxFree_12 :
    ∃ c : Fin 12 → Fin 12 → Fin 12 → Bool, OpenProblemsLab.BoxFree.BoxFree c :=
  OpenProblemsLab.BoxFree.exists_boxFree_12

/-- A box-free colouring of `[14]³` exists. -/
theorem boxFree_14 :
    ∃ c : Fin 14 → Fin 14 → Fin 14 → Bool, OpenProblemsLab.BoxFree.BoxFree c :=
  OpenProblemsLab.BoxFree.exists_boxFree_14

/-- A box-free colouring of `[15]³` exists. -/
theorem boxFree_15 :
    ∃ c : Fin 15 → Fin 15 → Fin 15 → Bool, OpenProblemsLab.BoxFree.BoxFree c :=
  OpenProblemsLab.BoxFree.Cube16.exists_boxFree_15

/-- A box-free colouring of `[16]³` exists. -/
theorem boxFree_16 :
    ∃ c : Fin 16 → Fin 16 → Fin 16 → Bool, OpenProblemsLab.BoxFree.BoxFree c :=
  OpenProblemsLab.BoxFree.Cube16.exists_boxFree_16

open OpenProblemsLab.BoxFree in
/-- `f` is *affine* on a box if its eight corner values are `a ⊕ b·i ⊕ c·j ⊕ d·l`. -/
example {k : Nat} (f : Fin k → Fin k → Fin k → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin k) :
    AffineOn f x₁ x₂ y₁ y₂ z₁ z₂ ↔ ∃ a b c d : Bool, ∀ i j l : Bool,
      f (if i then x₂ else x₁) (if j then y₂ else y₁) (if l then z₂ else z₁) =
        xor a (xor (b && i) (xor (c && j) (d && l))) :=
  Iff.rfl

open OpenProblemsLab.BoxFree in
/-- Doubling lemma: a colouring of `[k]³` that is affine on no box doubles to a box-free
colouring of `[2k]³`. -/
theorem doubling {k : Nat} (hk : 0 < k) (f : Fin k → Fin k → Fin k → Bool)
    (hf : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin k, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ →
      ¬ AffineOn f x₁ x₂ y₁ y₂ z₁ z₂) :
    BoxFree (double hk f) :=
  double_boxFree hk f hf

open OpenProblemsLab.BoxFree.NoAffine10 in
/-- The affine-box-free notion used below (`NoAffine10` writes xor as `^^`; it is the same
condition as `AffineOn` above), unfolded. -/
example {k : ℕ} (f : Fin k → Fin k → Fin k → Bool) :
    AffineBoxFree f ↔ ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin k, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ →
      ¬ ∃ a b c d : Bool, ∀ i j l : Bool,
        f (if i then x₂ else x₁) (if j then y₂ else y₁) (if l then z₂ else z₁) =
          (a ^^ (b && i) ^^ (c && j) ^^ (d && l)) :=
  Iff.rfl

open OpenProblemsLab.BoxFree.NoAffine10 in
/-- No colouring of `[k]³` with `k ≥ 10` is affine on no box. -/
theorem no_affineBoxFree_ge_10 {k : ℕ} (hk : 10 ≤ k) :
    ¬ ∃ f : Fin k → Fin k → Fin k → Bool, AffineBoxFree f :=
  no_affineBoxFree hk

open OpenProblemsLab.BoxFree.NoAffine10 in
/-- No colouring of `[k]³` with `k ≥ 9` is affine on no box (BF-6 complete), so doubling gives
box-free cubes of side at most 16. -/
theorem no_affineBoxFree_ge_9 {k : ℕ} (hk : 9 ≤ k) :
    ¬ ∃ f : Fin k → Fin k → Fin k → Bool, AffineBoxFree f :=
  OpenProblemsLab.BoxFree.NoAffine9.no_affineBoxFree_ge9 hk

/- ## Erdős Problem #840 (quasi-Sidon sets)

`Erdos840.IsQuasiSidonConstant c` and `Constant1a.C1a` are both from `formal-conjectures`:
`c` is attained by sets `A_N ⊆ [1, N]` with `|A_N| ~ c √N` and `|A_N + A_N| ~ C(|A_N|, 2)`, and
`C1a` is Tao's autocorrelation constant 1a. -/

/-- Every quasi-Sidon constant `c` satisfies `c² · C1a ≤ 4`. -/
theorem erdos840_sq_mul_C1a_le {c : ℝ} (hc : Erdos840.IsQuasiSidonConstant c) :
    c ^ 2 * Constant1a.C1a ≤ 4 :=
  Erdos840Lab.sq_mul_C1a_le hc

/-- With `C1a ≥ 131/100` (a Lean theorem of P. Akhtyamov, Palomar PALOMAR-2026-11-27-000088 v2,
built on a newer toolchain and so taken as a hypothesis here), every quasi-Sidon constant is at
most `20/√131 ≈ 1.7474`. -/
theorem erdos840_le (h131 : (131 / 100 : ℝ) ≤ Constant1a.C1a) {c : ℝ}
    (hc : Erdos840.IsQuasiSidonConstant c) : c ≤ 20 / Real.sqrt 131 :=
  Erdos840Lab.le_of_C1a_ge h131 hc

end OpenProblemsLab.Spec
