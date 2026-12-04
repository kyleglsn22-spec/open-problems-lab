import Lab.BoxFree.NoAffine10
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# No affine-box-free 9-block (BF-6, the `k = 9` case)

Paper source: `explorer/box-free/doubling/counting.md`, section "k = 9 is impossible" (PR 1342,
internal audit PASS). With `Lab/BoxFree/NoAffine10.lean` (the counting part, `k ≥ 10`) this
finishes BF-6 in Lean: **no `f : [k]³ → 𝔽₂` with `k ≥ 9` is affine on no box**, so the doubling
construction of `Lab/BoxFree/Cube16.lean` gives box-free cubes of side at most 16.
The idea to formalise this step came from an external AI review (Gemini).

## The proof, step by step (`counting.md`, "k = 9")

* `lower_count`: the lower half of the double count of `NoAffine10.counting_bound`, kept as a
  separate statement: at least `k(k − 1)·k(k − 1)·(k − 4)` triples (layer, ordered rectangle)
  are odd.
* `row_pair_tight`: at `k = 9` both halves of the count meet (`25920 = 25920`), so in every layer
  every pair of distinct rows gives exactly `40 = 2·w·(9 − w)` odd ordered rectangles, where `w`
  is the number of columns where the two rows differ. Hence `w ∈ {4, 5}`
  ("consequence 1" in `counting.md`).
* `sgnMat`: the ±1 matrix `M y z = (−1)^{f(x, y, z)}` of one layer, with each row multiplied by
  the product `p_y` of its entries. Rows `y ≠ y'` then have inner product
  `p_y p_{y'} (9 − 2w) = p_y p_{y'} (−1)^w = 1` (since `(−1)^w = p_y p_{y'}`), so
  `M' M'ᵀ = 8·1 + J` (`gram_eq`).
* `det_eight_add_J`: `det (8·1 + J) = 2²⁴·17` (matrix determinant lemma, over `ℚ`).
* `no_affineBoxFree_9`: `det(M')² = 2²⁴·17`, but `16888² < 2²⁴·17 < 16889²`, so no integer
  squares to it.
* `no_affineBoxFree_ge9`: every `k ≥ 9`, via the corner 9-block.
-/

namespace OpenProblemsLab.BoxFree.NoAffine9

open Finset Matrix
open OpenProblemsLab.BoxFree.NoAffine10

variable {k : ℕ}

/-- The lower half of the double count in `NoAffine10.counting_bound`. -/
theorem lower_count {f : Fin k → Fin k → Fin k → Bool} (hf : AffineBoxFree f) :
    k * (k - 1) * (k * (k - 1) * (k - 4)) ≤
      ∑ x : Fin k, ∑ y₁ : Fin k, ∑ y₂ : Fin k, ∑ z₁ : Fin k, ∑ z₂ : Fin k,
        (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) := by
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

/-- The odd ordered rectangles of layer `x` on rows `y₁, y₂`. -/
def oddCount (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ : Fin k) : ℕ :=
  ∑ z₁ : Fin k, ∑ z₂ : Fin k, (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0)

/-- Number of columns where rows `y₁, y₂` of layer `x` differ. -/
def diffCount (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ : Fin k) : ℕ :=
  ((univ : Finset (Fin k)).filter (fun z => (f x y₁ z ^^ f x y₂ z) = true)).card

/-- Exact form of Lemma 2: `oddCount = 2·w·(k − w)`. -/
theorem oddCount_eq (f : Fin k → Fin k → Fin k → Bool) (x y₁ y₂ : Fin k) :
    oddCount f x y₁ y₂ = 2 * (diffCount f x y₁ y₂ * (k - diffCount f x y₁ y₂)) := by
  set d : Fin k → Bool := fun z => f x y₁ z ^^ f x y₂ z with hd
  have hrect : ∀ z₁ z₂, rect f x y₁ y₂ z₁ z₂ = (d z₁ ^^ d z₂) := by
    intro z₁ z₂
    simp only [hd, rect]
    cases f x y₁ z₁ <;> cases f x y₁ z₂ <;> cases f x y₂ z₁ <;> cases f x y₂ z₂ <;> rfl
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
  unfold oddCount
  simp only [hrect]
  rw [Finset.sum_congr rfl fun z₁ _ => hinner z₁, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_id, Nat.cast_id]
  have hw : diffCount f x y₁ y₂ = ((univ : Finset (Fin k)).filter (fun z => d z = true)).card := rfl
  rw [hw]
  generalize ((univ : Finset (Fin k)).filter (fun z => d z = true)).card = w at hsplit ⊢
  generalize ((univ : Finset (Fin k)).filter (fun z => ¬ d z = true)).card = w' at hsplit ⊢
  have : k - w = w' := by omega
  rw [this]
  ring

/-- At `k = 9` the count is tight: two distinct rows of a layer differ in 4 or 5 columns. -/
theorem row_pair_tight {f : Fin 9 → Fin 9 → Fin 9 → Bool} (hf : AffineBoxFree f)
    (x y₁ y₂ : Fin 9) (hy : y₁ ≠ y₂) :
    diffCount f x y₁ y₂ = 4 ∨ diffCount f x y₁ y₂ = 5 := by
  -- each term is at most its bound
  have hle : ∀ x y₁ y₂ : Fin 9, oddCount f x y₁ y₂ ≤ if y₁ = y₂ then 0 else 40 := by
    intro x y₁ y₂
    have := sum_odd_rect_le f x y₁ y₂
    simpa [oddCount] using this
  by_contra hne
  have hlt : oddCount f x y₁ y₂ < 40 := by
    rw [oddCount_eq]
    have hw : diffCount f x y₁ y₂ ≤ 9 := by
      unfold diffCount
      exact (Finset.card_le_univ _).trans (by simp)
    interval_cases (diffCount f x y₁ y₂) <;> simp_all
  have hstrict : ∑ x' : Fin 9, ∑ y₁' : Fin 9, ∑ y₂' : Fin 9, oddCount f x' y₁' y₂' <
      ∑ x' : Fin 9, ∑ y₁' : Fin 9, ∑ y₂' : Fin 9, (if y₁' = y₂' then 0 else 40) := by
    apply Finset.sum_lt_sum (fun x' _ => sum_le_sum fun a _ => sum_le_sum fun b _ => hle x' a b)
    refine ⟨x, mem_univ _, ?_⟩
    apply Finset.sum_lt_sum (fun a _ => sum_le_sum fun b _ => hle x a b)
    refine ⟨y₁, mem_univ _, ?_⟩
    apply Finset.sum_lt_sum (fun b _ => hle x y₁ b)
    exact ⟨y₂, mem_univ _, by simpa [hy] using hlt⟩
  have hlow := lower_count hf
  have hrhs : ∑ x' : Fin 9, ∑ y₁' : Fin 9, ∑ y₂' : Fin 9,
      (if y₁' = y₂' then 0 else 40 : ℕ) = 25920 := by
    simp only [sum_offDiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlhs : ∑ x' : Fin 9, ∑ y₁' : Fin 9, ∑ y₂' : Fin 9, oddCount f x' y₁' y₂' =
      ∑ x : Fin 9, ∑ y₁ : Fin 9, ∑ y₂ : Fin 9, ∑ z₁ : Fin 9, ∑ z₂ : Fin 9,
        (if rect f x y₁ y₂ z₁ z₂ = true then 1 else 0) := rfl
  rw [← hlhs] at hlow
  rw [hrhs] at hstrict
  norm_num at hlow
  omega

/-! ## The ±1 matrix of a layer -/

/-- `±1` entry: `(−1)^{b}`. -/
def sgn (b : Bool) : ℤ := if b then -1 else 1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

lemma sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> rfl

/-- Product of the entries of row `y` of layer `x`. -/
def rowSign (f : Fin 9 → Fin 9 → Fin 9 → Bool) (x y : Fin 9) : ℤ := ∏ z : Fin 9, sgn (f x y z)

lemma rowSign_mul_self (f : Fin 9 → Fin 9 → Fin 9 → Bool) (x y : Fin 9) :
    rowSign f x y * rowSign f x y = 1 := by
  unfold rowSign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun z _ => sgn_mul_self _

/-- The normalised `±1` matrix of layer `x`: row `y` multiplied by its row sign. -/
def sgnMat (f : Fin 9 → Fin 9 → Fin 9 → Bool) (x : Fin 9) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun y z => rowSign f x y * sgn (f x y z)

/-- Inner product of two rows of the plain `±1` matrix: `9 − 2w`. -/
lemma inner_eq (f : Fin 9 → Fin 9 → Fin 9 → Bool) (x y₁ y₂ : Fin 9) :
    ∑ z : Fin 9, sgn (f x y₁ z) * sgn (f x y₂ z) = 9 - 2 * (diffCount f x y₁ y₂ : ℤ) := by
  have : ∀ z, sgn (f x y₁ z) * sgn (f x y₂ z) =
      1 - 2 * (if (f x y₁ z ^^ f x y₂ z) = true then 1 else 0) := by
    intro z; cases f x y₁ z <;> cases f x y₂ z <;> rfl
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Finset.sum_boole]
  simp [diffCount]

/-- `∏_z (−1)^{[row y₁ ≠ row y₂ at z]} = rowSign y₁ · rowSign y₂`, i.e. `(−1)^w`. -/
lemma parity_eq (f : Fin 9 → Fin 9 → Fin 9 → Bool) (x y₁ y₂ : Fin 9) :
    (-1 : ℤ) ^ diffCount f x y₁ y₂ = rowSign f x y₁ * rowSign f x y₂ := by
  unfold rowSign diffCount
  rw [← Finset.prod_mul_distrib, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun z _ => ?_
  cases f x y₁ z <;> cases f x y₂ z <;> rfl

/-- **The Gram matrix**: `M' M'ᵀ = 8·1 + J`. -/
theorem gram_eq {f : Fin 9 → Fin 9 → Fin 9 → Bool} (hf : AffineBoxFree f) (x : Fin 9) :
    sgnMat f x * (sgnMat f x)ᵀ = (8 : Matrix (Fin 9) (Fin 9) ℤ) + Matrix.of fun _ _ => 1 := by
  ext y₁ y₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sgnMat, Matrix.of_apply, Matrix.add_apply]
  have hre : ∑ z : Fin 9, rowSign f x y₁ * sgn (f x y₁ z) * (rowSign f x y₂ * sgn (f x y₂ z)) =
      rowSign f x y₁ * rowSign f x y₂ * ∑ z : Fin 9, sgn (f x y₁ z) * sgn (f x y₂ z) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
  rw [hre, inner_eq]
  by_cases hy : y₁ = y₂
  · subst hy
    have hd : diffCount f x y₁ y₁ = 0 := by simp [diffCount]
    rw [hd, rowSign_mul_self]
    simp [Matrix.ofNat_apply]
  · have hp := parity_eq f x y₁ y₂
    have hoff : (8 : Matrix (Fin 9) (Fin 9) ℤ) y₁ y₂ = 0 := by
      simp [Matrix.ofNat_apply, hy]
    rw [hoff, ← hp]
    rcases row_pair_tight hf x y₁ y₂ hy with h | h <;> rw [h] <;> norm_num

/-! ## The determinant of `8·1 + J` -/

/-- `det (8·1 + J) = 2²⁴·17` for the 9 × 9 all-ones `J`. -/
theorem det_eight_add_J :
    ((8 : Matrix (Fin 9) (Fin 9) ℤ) + Matrix.of fun _ _ => 1).det = 2 ^ 24 * 17 := by
  -- work over ℚ, where `8·1 + J = 8·(1 + col u * row v)` with `u = 1/8`, `v = 1`
  have hq : ((8 : Matrix (Fin 9) (Fin 9) ℚ) + Matrix.of fun _ _ => 1).det = 2 ^ 24 * 17 := by
    have hfac : ((8 : Matrix (Fin 9) (Fin 9) ℚ) + Matrix.of fun _ _ => 1) =
        (8 : ℚ) • (1 + Matrix.replicateCol (Fin 1) (fun _ : Fin 9 => (1 / 8 : ℚ)) *
          Matrix.replicateRow (Fin 1) (fun _ : Fin 9 => (1 : ℚ))) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.ofNat_apply,
        Matrix.one_apply]
      split_ifs <;> norm_num
    have hl := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
      (fun _ : Fin 9 => (1 / 8 : ℚ)) (fun _ : Fin 9 => (1 : ℚ))
    rw [hfac, Matrix.det_smul]
    erw [hl]
    simp [dotProduct]
    norm_num
  have hmap := (Int.castRingHom ℚ).map_det ((8 : Matrix (Fin 9) (Fin 9) ℤ) + Matrix.of fun _ _ => 1)
  have hm : (Int.castRingHom ℚ).mapMatrix ((8 : Matrix (Fin 9) (Fin 9) ℤ) + Matrix.of fun _ _ => 1)
      = ((8 : Matrix (Fin 9) (Fin 9) ℚ) + Matrix.of fun _ _ => 1) := by
    ext i j
    simp [Matrix.ofNat_apply]
  rw [hm, hq] at hmap
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_pow]
  simpa using hmap

/-! ## No affine-box-free 9-block -/

/-- **No affine-box-free 9-block** (BF-6, `k = 9`). -/
theorem no_affineBoxFree_9 : ¬ ∃ f : Fin 9 → Fin 9 → Fin 9 → Bool, AffineBoxFree f := by
  rintro ⟨f, hf⟩
  have hg := congrArg Matrix.det (gram_eq hf 0)
  rw [Matrix.det_mul, Matrix.det_transpose, det_eight_add_J] at hg
  set d := (sgnMat f 0).det
  -- `d² = 2²⁴·17` has no integer solution: `16888² < 2²⁴·17 < 16889²`
  have h1 : d * d = 285212672 := by rw [hg]; norm_num
  rcases le_or_gt d 0 with hd | hd
  · rcases le_or_gt d (-16889) with h | h <;> nlinarith
  · rcases le_or_gt d 16888 with h | h <;> nlinarith

/-- **No affine-box-free cube of side `k ≥ 9`** (BF-6 complete): its corner 9-block would be one.
So the doubling construction gives box-free cubes of side at most 16. -/
theorem no_affineBoxFree_ge9 (hk : 9 ≤ k) :
    ¬ ∃ f : Fin k → Fin k → Fin k → Bool, AffineBoxFree f := by
  rintro ⟨f, hf⟩
  exact no_affineBoxFree_9 ⟨_, AffineBoxFree.restrict hk hf⟩

end OpenProblemsLab.BoxFree.NoAffine9
