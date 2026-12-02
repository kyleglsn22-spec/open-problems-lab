import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No affine-box-free 10-block (BF-6, counting part)

Paper source: `explorer/box-free/doubling/counting.md` (PR 1342, internal audit PASS), ledger entry
BF-6 in `ledger/box-free-cubes.md`. Proof-task issue #4016.

The doubling construction of `Lab/BoxFree/Cube16.lean` turns an `f : [k]³ → 𝔽₂` that is
**affine on no box** into a box-free `2k`-cube. This file proves the counting half of BF-6:
such an `f` satisfies `k·⌊k²/4⌋ ≥ ⌊(k − 4)·k·(k − 1)/2⌋`, so none exists for `k = 10`, and (since
the property passes to sub-cubes) none exists for any `k ≥ 10`. The case `k = 9` (Barba's
determinant bound) is out of scope.

## Definitions and how they map to `counting.md`

* `𝔽₂` is `Bool`, with addition `xor` (`^^`). A cube is `f : Fin k → Fin k → Fin k → Bool`, as
  for `BoxFree` in `Lab/BoxFree/Cube12.lean`.
* `AffineOn f x₁ x₂ y₁ y₂ z₁ z₂`: on the box `{x₁,x₂}×{y₁,y₂}×{z₁,z₂}`, written with local
  coordinates `i, j, l ∈ {0,1}` (`0 ↦ x₁`, `1 ↦ x₂`, and likewise for `y`, `z`), `f` equals an
  affine function `a + b·i + c·j + d·l` over `𝔽₂`. This is the "affine `a + b·i + c·j + d·l`" of
  Lemma 1.
* `AffineBoxFree f`: `f` is affine on no box with two distinct values in every coordinate
  ("affine on no box `{x₁,x₂}×{y₁,y₂}×{z₁,z₂}`").
* `rect f x y₁ y₂ z₁ z₂`: the parity (`𝔽₂`-weight) of `f_x = f(x,·,·)` on the rectangle
  `R = {y₁,y₂}×{z₁,z₂}`; `f_x` is *odd* on `R` when it is `true`.

## The proof, step by step

* `affineOn_of_same_class` (**Lemma 1**, the direction used): if `x₁ ≠ x₂` are both even on `R`
  and have the same even class, `f` is affine on `{x₁,x₂}×R`. The class of an even `f_x` is
  recorded by `evenKey`, two bits (`f(x,y₁,z₁)+f(x,y₁,z₂)`, `f(x,y₁,z₁)+f(x,y₂,z₁)`), which fix
  `f_x` up to adding `1111`.
* `card_odd_layers` (the bullet after Lemma 1): for `y₁ ≠ y₂`, `z₁ ≠ z₂`, at least `k − 4` layers
  are odd on `R`, because the even layers inject into the 4 even classes.
* `sum_odd_rect_le` (**Lemma 2**, per row pair): for rows `y₁, y₂` of one layer, the number of
  (ordered) column pairs giving an odd rectangle is `2·w·(k − w) ≤ 2⌊k²/4⌋`.
* `counting_bound` (**the double count**): count triples (layer, ordered rectangle) with odd
  weight. Ordered pairs are used throughout (`counting.md` uses unordered ones), which multiplies
  both sides by the same factor 4. The result is `(k − 4)·k·(k − 1) ≤ 2·k·⌊k²/4⌋`, and
  `counting_bound_floor` is the issue's form `⌊(k − 4)·k·(k − 1)/2⌋ ≤ k·⌊k²/4⌋`.
* `no_affineBoxFree_10`: at `k = 10`, `540 ≤ 500` fails.
* `AffineBoxFree.restrict` and `no_affineBoxFree` (`k ≥ 10`): the corner sub-cube of side 10 of an
  affine-box-free cube is affine-box-free.
-/

namespace OpenProblemsLab.BoxFree.NoAffine10

open Finset

/-! ## Definitions -/

/-- `f` is affine over `𝔽₂` on the box `{x₁,x₂}×{y₁,y₂}×{z₁,z₂}`: in local coordinates
`i, j, l ∈ {0,1}` (`false ↦ x₁`, `true ↦ x₂`, and likewise for `y`, `z`) it equals
`a + b·i + c·j + d·l`. -/
def AffineOn {k : ℕ} (f : Fin k → Fin k → Fin k → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin k) : Prop :=
  ∃ a b c d : Bool, ∀ i j l : Bool,
    f (if i then x₂ else x₁) (if j then y₂ else y₁) (if l then z₂ else z₁) =
      (a ^^ (b && i) ^^ (c && j) ^^ (d && l))

/-- `f` is affine on no box with two distinct values in every coordinate. -/
def AffineBoxFree {k : ℕ} (f : Fin k → Fin k → Fin k → Bool) : Prop :=
  ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin k, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ → ¬ AffineOn f x₁ x₂ y₁ y₂ z₁ z₂

/-- The parity of `f_x = f(x,·,·)` on the rectangle `{y₁,y₂}×{z₁,z₂}` (`true` = odd). -/
def rect {k : ℕ} (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ z₁ z₂ : Fin k) : Bool :=
  f x y₁ z₁ ^^ f x y₁ z₂ ^^ f x y₂ z₁ ^^ f x y₂ z₂

/-- The class of an even `f_x` on `{y₁,y₂}×{z₁,z₂}`: it determines `f_x` up to adding `1111`. -/
def evenKey {k : ℕ} (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ z₁ z₂ : Fin k) : Bool × Bool :=
  (f x y₁ z₁ ^^ f x y₁ z₂, f x y₁ z₁ ^^ f x y₂ z₁)

variable {k : ℕ}

/-! ## Lemma 1: two even layers of the same class give an affine box -/

/-- **Lemma 1** (the direction used): if `f_{x₁}` and `f_{x₂}` are both even on
`R = {y₁,y₂}×{z₁,z₂}` and have the same class, then `f` is affine on `{x₁,x₂}×R`. -/
theorem affineOn_of_same_class (f : Fin k → Fin k → Fin k → Bool) {x₁ x₂ y₁ y₂ z₁ z₂ : Fin k}
    (h₁ : rect f x₁ y₁ y₂ z₁ z₂ = false) (h₂ : rect f x₂ y₁ y₂ z₁ z₂ = false)
    (hkey : evenKey f x₁ y₁ y₂ z₁ z₂ = evenKey f x₂ y₁ y₂ z₁ z₂) :
    AffineOn f x₁ x₂ y₁ y₂ z₁ z₂ := by
  unfold rect at h₁ h₂
  unfold evenKey at hkey
  simp only [Prod.mk.injEq] at hkey
  obtain ⟨hk₁, hk₂⟩ := hkey
  refine ⟨f x₁ y₁ z₁, f x₁ y₁ z₁ ^^ f x₂ y₁ z₁, f x₁ y₁ z₁ ^^ f x₁ y₂ z₁,
    f x₁ y₁ z₁ ^^ f x₁ y₁ z₂, ?_⟩
  intro i j l
  cases i <;> cases j <;> cases l <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
  · revert h₁ h₂ hk₁ hk₂
    generalize f x₁ y₁ z₁ = a₀; generalize f x₁ y₁ z₂ = a₁; generalize f x₁ y₂ z₁ = a₂
    generalize f x₁ y₂ z₂ = a₃; generalize f x₂ y₁ z₁ = b₀; generalize f x₂ y₁ z₂ = b₁
    generalize f x₂ y₂ z₁ = b₂; generalize f x₂ y₂ z₂ = b₃
    revert a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃
    decide

/-! ## At most four even layers on each rectangle -/

/-- The bullet after Lemma 1: on a rectangle with `y₁ ≠ y₂` and `z₁ ≠ z₂`, at most 4 layers
are even, so at least `k − 4` layers are odd. -/
theorem card_odd_layers {f : Fin k → Fin k → Fin k → Bool} (hf : AffineBoxFree f)
    {y₁ y₂ z₁ z₂ : Fin k} (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) :
    k - 4 ≤ ∑ x : Fin k, (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun x => rect f x y₁ y₂ z₁ z₂ = true)
  beta_reduce at hsplit
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hE4 : ((univ : Finset (Fin k)).filter (fun x => ¬ rect f x y₁ y₂ z₁ z₂ = true)).card ≤ 4 := by
    have := Finset.card_le_card_of_injOn
      (s := (univ : Finset (Fin k)).filter (fun x => ¬ rect f x y₁ y₂ z₁ z₂ = true))
      (t := (univ : Finset (Bool × Bool)))
      (fun x => evenKey f x y₁ y₂ z₁ z₂) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
    · simpa using this
    · intro x₁ hx₁ x₂ hx₂ hkey
      by_contra hne
      have h₁ : rect f x₁ y₁ y₂ z₁ z₂ = false := by
        simpa using hx₁
      have h₂ : rect f x₂ y₁ y₂ z₁ z₂ = false := by
        simpa using hx₂
      exact hf x₁ x₂ y₁ y₂ z₁ z₂ hne hy hz (affineOn_of_same_class f h₁ h₂ hkey)
  rw [Finset.sum_boole, Nat.cast_id]
  omega

/-! ## Lemma 2: odd rectangles in one layer -/

/-- `w·(k − w) ≤ ⌊k²/4⌋`. -/
lemma mul_sub_le_sq_div_four {w k : ℕ} (hw : w ≤ k) : w * (k - w) ≤ k * k / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hw
  rw [Nat.add_sub_cancel_left]
  nlinarith [sq_nonneg ((w : ℤ) - u), Nat.zero_le (w * u)]

/-- For `d : [k] → 𝔽₂`, the number of ordered pairs `(z₁, z₂)` with `d z₁ ≠ d z₂` is
`2·w·(k − w) ≤ 2⌊k²/4⌋`, where `w` is the weight of `d`. -/
lemma sum_xor_le (d : Fin k → Bool) :
    ∑ z₁ : Fin k, ∑ z₂ : Fin k, (if (d z₁ ^^ d z₂) = true then 1 else 0) ≤ 2 * (k * k / 4) := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun z => d z = true)
  beta_reduce at hsplit
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have hinner : ∀ z₁ : Fin k, ∑ z₂ : Fin k, (if (d z₁ ^^ d z₂) = true then 1 else 0) =
      if d z₁ = true then ((univ : Finset (Fin k)).filter (fun z => ¬ d z = true)).card
      else ((univ : Finset (Fin k)).filter (fun z => d z = true)).card := by
    intro z₁
    rw [Finset.sum_boole, Nat.cast_id]
    cases h : d z₁ <;> simp
  rw [Finset.sum_congr rfl fun z₁ _ => hinner z₁, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
  generalize ((univ : Finset (Fin k)).filter (fun z => d z = true)).card = w at hsplit ⊢
  generalize ((univ : Finset (Fin k)).filter (fun z => ¬ d z = true)).card = w' at hsplit ⊢
  have hle := mul_sub_le_sq_div_four (w := w) (k := k) (by omega)
  have : k - w = w' := by omega
  rw [this] at hle
  rw [Nat.mul_comm w' w]
  omega

/-- **Lemma 2** (per row pair `y₁ ≠ y₂` of the layer `x`; for `y₁ = y₂` every rectangle is
even): the number of ordered column pairs `(z₁, z₂)` on which `f_x` is odd is at most
`2⌊k²/4⌋`, and it is `0` when `y₁ = y₂`. -/
theorem sum_odd_rect_le (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ : Fin k) :
    ∑ z₁ : Fin k, ∑ z₂ : Fin k, (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) ≤
      if y₁ = y₂ then 0 else 2 * (k * k / 4) := by
  split_ifs with hy
  · subst hy
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro z₁ _
    apply Finset.sum_eq_zero
    intro z₂ _
    unfold rect
    cases f x y₁ z₁ <;> cases f x y₁ z₂ <;> rfl
  · have := sum_xor_le (fun z => f x y₁ z ^^ f x y₂ z)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
    unfold rect
    cases f x y₁ z₁ <;> cases f x y₁ z₂ <;> cases f x y₂ z₁ <;> cases f x y₂ z₂ <;> rfl

/-! ## The double count -/

/-- `∑_{a, b} [a ≠ b]·c = k(k − 1)·c`. -/
lemma sum_offDiag (c : ℕ) :
    ∑ a : Fin k, ∑ b : Fin k, (if a = b then 0 else c) = k * (k - 1) * c := by
  have h : ∀ a : Fin k, ∑ b : Fin k, (if a = b then 0 else c) = (k - 1) * c := by
    intro a
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_id]
    congr 1
    rw [Finset.filter_ne, Finset.card_erase_of_mem (mem_univ a), Finset.card_univ,
      Fintype.card_fin]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

/-- **The double count (BF-6).** If `f : [k]³ → 𝔽₂` is affine on no box, then
`(k − 4)·k·(k − 1) ≤ 2·k·⌊k²/4⌋`. We count the pairs (layer `x`, ordered rectangle
`(y₁, y₂, z₁, z₂)`) on which `f_x` is odd. -/
theorem counting_bound {f : Fin k → Fin k → Fin k → Bool} (hf : AffineBoxFree f) :
    (k - 4) * (k * (k - 1)) ≤ 2 * k * (k * k / 4) := by
  -- Upper bound from Lemma 2: at most `k · k(k − 1) · 2⌊k²/4⌋`.
  have hup : ∑ x : Fin k, ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
      (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) ≤ k * (k * (k - 1) * (2 * (k * k / 4))) := by
    calc _ ≤ ∑ x : Fin k, ∑ y₁ : Fin k, ∑ y₂ : Fin k, (if y₁ = y₂ then 0 else 2 * (k * k / 4)) :=
          sum_le_sum fun x _ => sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ =>
            sum_odd_rect_le f x y₁ y₂
      _ = _ := by
          simp only [sum_offDiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_id]
  -- Lower bound from Lemma 1: at least `k(k − 1) · k(k − 1) · (k − 4)`.
  have hlow : k * (k - 1) * (k * (k - 1) * (k - 4)) ≤
      ∑ x : Fin k, ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
        (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) := by
    -- move the sum over layers inside
    have hcomm : ∑ x : Fin k, ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
        (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) =
        ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k, ∑ x : Fin k,
        (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) :=
      Finset.sum_comm.trans <| sum_congr rfl fun _ _ =>
        Finset.sum_comm.trans <| sum_congr rfl fun _ _ =>
          Finset.sum_comm.trans <| sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm]
    have h2 : ∀ y₁ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
        (if y₁ = y₂ then 0 else if z₁ = z₂ then 0 else k - 4) =
          if y₁ = y₂ then 0 else k * (k - 1) * (k - 4) := by
      intro y₁ y₂
      split_ifs with hy
      · simp
      · exact sum_offDiag (k - 4)
    calc k * (k - 1) * (k * (k - 1) * (k - 4))
        = ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
            (if y₁ = y₂ then 0 else if z₁ = z₂ then 0 else k - 4) := by
          simp only [h2, sum_offDiag]
      _ ≤ _ := by
          refine sum_le_sum fun y₁ _ => sum_le_sum fun y₂ _ =>
            sum_le_sum fun z₁ _ => sum_le_sum fun z₂ _ => ?_
          split_ifs with hy hz
          · exact Nat.zero_le _
          · exact Nat.zero_le _
          · exact card_odd_layers hf hy hz
  have hN := hlow.trans hup
  -- Divide by `k(k − 1)`.
  rcases Nat.eq_zero_or_pos (k * (k - 1)) with hP | hP
  · have : k - 4 = 0 := by
      rcases Nat.lt_or_ge k 2 with h | h
      · omega
      · exfalso
        have : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
        omega
    simp [this]
  · have h3 : k * (k - 1) * (k * (k - 1) * (k - 4)) ≤
        k * (k - 1) * (k * (2 * (k * k / 4))) := by
      calc _ ≤ _ := hN
        _ = _ := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 hP
    calc (k - 4) * (k * (k - 1)) = k * (k - 1) * (k - 4) := by ring
      _ ≤ k * (2 * (k * k / 4)) := h4
      _ = 2 * k * (k * k / 4) := by ring

/-- The issue's form of BF-6: `⌊(k − 4)·k·(k − 1)/2⌋ ≤ k·⌊k²/4⌋`. -/
theorem counting_bound_floor {f : Fin k → Fin k → Fin k → Bool} (hf : AffineBoxFree f) :
    (k - 4) * k * (k - 1) / 2 ≤ k * (k * k / 4) := by
  have h := counting_bound hf
  rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
  calc (k - 4) * k * (k - 1) = (k - 4) * (k * (k - 1)) := by ring
    _ ≤ 2 * k * (k * k / 4) := h
    _ ≤ 2 * (k * (k * k / 4)) + (2 - 1) := by rw [Nat.mul_assoc]; omega

/-! ## No affine-box-free cube of side 10 or more -/

/-- **No affine-box-free 10-block**: `540 ≤ 500` is false. -/
theorem no_affineBoxFree_10 : ¬ ∃ f : Fin 10 → Fin 10 → Fin 10 → Bool, AffineBoxFree f := by
  rintro ⟨f, hf⟩
  have := counting_bound hf
  norm_num at this

/-- Restricting an affine-box-free cube to a corner sub-cube keeps it affine-box-free. -/
theorem AffineBoxFree.restrict {n m : ℕ} (h : m ≤ n) {f : Fin n → Fin n → Fin n → Bool}
    (hf : AffineBoxFree f) :
    AffineBoxFree (fun x y z : Fin m => f (Fin.castLE h x) (Fin.castLE h y) (Fin.castLE h z)) := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz ⟨a, b, c, d, hab⟩
  have inj : ∀ p p' : Fin m, p ≠ p' → Fin.castLE h p ≠ Fin.castLE h p' := fun p p' hp e =>
    hp (Fin.ext (by simpa [Fin.ext_iff] using e))
  refine hf _ _ _ _ _ _ (inj _ _ hx) (inj _ _ hy) (inj _ _ hz) ⟨a, b, c, d, fun i j l => ?_⟩
  have := hab i j l
  cases i <;> cases j <;> cases l <;> simpa using this

/-- **No affine-box-free cube of side `k ≥ 10`**: its corner 10-block would be one. -/
theorem no_affineBoxFree (hk : 10 ≤ k) :
    ¬ ∃ f : Fin k → Fin k → Fin k → Bool, AffineBoxFree f := by
  rintro ⟨f, hf⟩
  exact no_affineBoxFree_10 ⟨_, AffineBoxFree.restrict hk hf⟩

end OpenProblemsLab.BoxFree.NoAffine10
