/-!
# A box-free 2-colouring of the 12 × 12 × 12 grid

Alm and Miller (arXiv 2611.19635) study the largest `n` such that the cells of the grid
`[n] × [n] × [n]` can be coloured with two colours so that no *box*
`{x₁, x₂} × {y₁, y₂} × {z₁, z₂}` (with `x₁ ≠ x₂`, `y₁ ≠ y₂`, `z₁ ≠ z₂`) has all eight
corners the same colour. Before this file, colourings were known up to `n = 11`, and every
colouring of the `21 × 21 × 21` grid has such a box. (Their Problem 1, "determine `m(11)`", the
least number of monochromatic boxes on the 11-cube, was answered `m(11) = 0` by the 11-cube.)

This file gives an explicit colouring of the `12 × 12 × 12` grid with no monochromatic box
(`cube12_boxFree`), found by a SAT search with a symmetry ansatz
(`explorer/box-free/` in this repository). The same colouring is stored in
`explorer/box-free/cube12.txt`, and `explorer/box-free/verify12.py` checks it independently.

**Encoding.** `rows[x][y]` is a 12-bit number whose bit `z` is the colour of cell
`(x, y, z)`. The checker `check` looks at every pair of x-planes and every pair of y-lines;
the bitwise AND of the four relevant rows marks the `z` where all four cells are `1`, and
`4095` XOR their bitwise OR marks the `z` where all four are `0`. A monochromatic box is
exactly two such marked `z`, so it suffices that each mask is `0` or a power of two. The kernel evaluates `check` (`decide +kernel`).
-/

namespace OpenProblemsLab.BoxFree

/-! ## The statement -/

/-- The box with sides `{x₁, x₂}`, `{y₁, y₂}`, `{z₁, z₂}` is monochromatic under `c`:
all eight corners have the same colour `b`. -/
def MonoBox {n : Nat} (c : Fin n → Fin n → Fin n → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin n) : Prop :=
  ∃ b : Bool, ∀ x y z : Fin n, (x = x₁ ∨ x = x₂) → (y = y₁ ∨ y = y₂) → (z = z₁ ∨ z = z₂) →
    c x y z = b

/-- `c` is box-free: no box with two distinct values in every coordinate is monochromatic. -/
def BoxFree {n : Nat} (c : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin n, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ → ¬ MonoBox c x₁ x₂ y₁ y₂ z₁ z₂

/-! ## The colouring -/

/-- `rows[x][y]`: bit `z` is the colour of cell `(x, y, z)`. -/
def rows : List (List Nat) := [
  [3666, 3745, 750, 3852, 1923, 3366, 347, 3284, 444, 2513, 619, 1085],
  [1141, 3426, 2732, 2232, 500, 2127, 1422, 1829, 1746, 3849, 851, 667],
  [2476, 245, 2379, 2695, 3000, 3123, 3597, 1179, 1388, 851, 1776, 1862],
  [3404, 2668, 469, 1419, 2738, 738, 2000, 318, 1593, 3221, 2889, 3111],
  [3009, 3353, 1714, 980, 1326, 2590, 3810, 207, 2103, 621, 1457, 3404],
  [3366, 159, 1331, 2482, 1876, 1581, 2762, 2952, 3905, 1272, 2277, 599],
  [1733, 1331, 3846, 1127, 2761, 3920, 1209, 2170, 2955, 828, 222, 2484],
  [918, 2396, 1179, 636, 1229, 1738, 3409, 2229, 2858, 3618, 3335, 993],
  [888, 1746, 2837, 1229, 3099, 413, 2854, 3395, 741, 490, 3630, 3312],
  [1055, 3972, 3672, 1394, 621, 2544, 821, 2857, 1351, 726, 3242, 2187],
  [2235, 963, 3552, 2889, 3158, 821, 111, 1652, 3226, 1295, 2964, 1960],
  [683, 558, 125, 3603, 2403, 1481, 2484, 1986, 3284, 3238, 1309, 2904]]

/-- The row of x-plane `x` and y-line `y`, as a 12-bit number. -/
def row (x y : Nat) : Nat := (rows.getD x []).getD y 0

/-- The colouring of the 12 × 12 × 12 grid. -/
def cube12 (x y z : Fin 12) : Bool := (row x y).testBit z

/-! ## The checker -/

/-- \`m\` has at most one bit set: it is \`0\` or a power of two \`2^k\` with \`k < 12\`. -/
def good (m : Nat) : Bool :=
  m == 0 || (List.range 12).any fun k => m == 2 ^ k

/-- Every pair of x-planes and every pair of y-lines passes both colour tests. -/
def check : Bool :=
  (List.range 12).all fun x₁ => (List.range 12).all fun x₂ =>
  (List.range 12).all fun y₁ => (List.range 12).all fun y₂ =>
    !(decide (x₁ < x₂) && decide (y₁ < y₂)) ||
      (good (row x₁ y₁ &&& row x₁ y₂ &&& row x₂ y₁ &&& row x₂ y₂) &&
       good (4095 ^^^ (row x₁ y₁ ||| row x₁ y₂ ||| row x₂ y₁ ||| row x₂ y₂)))

theorem check_eq_true : check = true := by decide +kernel

/-! ## Soundness -/

theorem good_spec {m : Nat} (h : good m = true) {z₁ z₂ : Nat} (hlt : z₁ < z₂) :
    ¬ (m.testBit z₁ = true ∧ m.testBit z₂ = true) := by
  intro ⟨a, b⟩
  simp only [good, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨k, _, h⟩
  · subst h; simp at a
  · subst h
    rw [Nat.testBit_two_pow] at a b
    have := of_decide_eq_true a
    have := of_decide_eq_true b
    omega

theorem testBit_4095 {z : Nat} (hz : z < 12) : (4095 : Nat).testBit z = true := by
  have : ∀ z, z < 12 → (4095 : Nat).testBit z = true := by decide
  exact this z hz

/-- The ordered case: `x₁ < x₂`, `y₁ < y₂`, `z₁ < z₂`. -/
theorem not_mono_lt (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 12) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ < z₂) :
    ¬ MonoBox cube12 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rintro ⟨b, hb⟩
  have hc := check_eq_true
  simp only [check, List.all_eq_true, List.mem_range] at hc
  have h := hc x₁ x₁.isLt x₂ x₂.isLt y₁ y₁.isLt y₂ y₂.isLt
  have hx' : (x₁ : Nat) < x₂ := hx
  have hy' : (y₁ : Nat) < y₂ := hy
  have hz' : (z₁ : Nat) < z₂ := hz
  simp only [hx', hy', decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    Bool.and_eq_true] at h
  obtain ⟨hA, hO⟩ := h
  have c := hb
  have e111 := c x₁ y₁ z₁ (.inl rfl) (.inl rfl) (.inl rfl)
  have e112 := c x₁ y₁ z₂ (.inl rfl) (.inl rfl) (.inr rfl)
  have e121 := c x₁ y₂ z₁ (.inl rfl) (.inr rfl) (.inl rfl)
  have e122 := c x₁ y₂ z₂ (.inl rfl) (.inr rfl) (.inr rfl)
  have e211 := c x₂ y₁ z₁ (.inr rfl) (.inl rfl) (.inl rfl)
  have e212 := c x₂ y₁ z₂ (.inr rfl) (.inl rfl) (.inr rfl)
  have e221 := c x₂ y₂ z₁ (.inr rfl) (.inr rfl) (.inl rfl)
  have e222 := c x₂ y₂ z₂ (.inr rfl) (.inr rfl) (.inr rfl)
  simp only [cube12] at e111 e112 e121 e122 e211 e212 e221 e222
  cases b with
  | true =>
    apply good_spec hA hz'
    simp [Nat.testBit_and, e111, e112, e121, e122, e211, e212, e221, e222]
  | false =>
    apply good_spec hO hz'
    simp [Nat.testBit_xor, Nat.testBit_or, testBit_4095 z₁.isLt, testBit_4095 z₂.isLt,
      e111, e112, e121, e122, e211, e212, e221, e222]

theorem MonoBox.swap_x {n : Nat} {c : Fin n → Fin n → Fin n → Bool} {x₁ x₂ y₁ y₂ z₁ z₂ : Fin n}
    (h : MonoBox c x₁ x₂ y₁ y₂ z₁ z₂) : MonoBox c x₂ x₁ y₁ y₂ z₁ z₂ :=
  let ⟨b, hb⟩ := h; ⟨b, fun x y z hx hy hz => hb x y z hx.symm hy hz⟩

theorem MonoBox.swap_y {n : Nat} {c : Fin n → Fin n → Fin n → Bool} {x₁ x₂ y₁ y₂ z₁ z₂ : Fin n}
    (h : MonoBox c x₁ x₂ y₁ y₂ z₁ z₂) : MonoBox c x₁ x₂ y₂ y₁ z₁ z₂ :=
  let ⟨b, hb⟩ := h; ⟨b, fun x y z hx hy hz => hb x y z hx hy.symm hz⟩

theorem MonoBox.swap_z {n : Nat} {c : Fin n → Fin n → Fin n → Bool} {x₁ x₂ y₁ y₂ z₁ z₂ : Fin n}
    (h : MonoBox c x₁ x₂ y₁ y₂ z₁ z₂) : MonoBox c x₁ x₂ y₁ y₂ z₂ z₁ :=
  let ⟨b, hb⟩ := h; ⟨b, fun x y z hx hy hz => hb x y z hx hy hz.symm⟩

theorem not_mono_z (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 12) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube12 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hz with h | h
  · exact not_mono_lt _ _ _ _ _ _ hx hy h
  · exact fun m => not_mono_lt _ _ _ _ _ _ hx hy h m.swap_z

theorem not_mono_y (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 12) (hx : x₁ < x₂) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube12 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hy with h | h
  · exact not_mono_z _ _ _ _ _ _ hx h hz
  · exact fun m => not_mono_z _ _ _ _ _ _ hx h hz m.swap_y

/-- **Main theorem.** The 12 × 12 × 12 grid has a 2-colouring with no monochromatic box. -/
theorem cube12_boxFree : BoxFree cube12 := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
  rcases Fin.lt_or_lt_of_ne hx with h | h
  · exact not_mono_y _ _ _ _ _ _ h hy hz
  · exact fun m => not_mono_y _ _ _ _ _ _ h hy hz m.swap_x

/-- Hence the largest box-free cube has side at least 12 (and at most 20, by Alm–Miller). -/
theorem exists_boxFree_12 : ∃ c : Fin 12 → Fin 12 → Fin 12 → Bool, BoxFree c :=
  ⟨cube12, cube12_boxFree⟩

end OpenProblemsLab.BoxFree
