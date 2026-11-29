import Lab.BoxFree.Cube12

/-!
# A box-free 2-colouring of the 14 × 14 × 14 grid

Same statement (`MonoBox`, `BoxFree` from `Lab.BoxFree.Cube12`) and same checking method as the
12-cube file. The colouring was found by the symmetric-ansatz SAT search of issue #574
(`explorer/box-free/certs/cube14_chunk8.json`, spec `n=14,q=14,shift=1,tflip=1,H=9,rot=0,neg=none`).
Encoding: `rows14[x][y]` is a 14-bit number whose bit `z` is the colour of cell `(x, y, z)`
(the certificate stores the same colour as character `y*14+z` of string `x`).
With Alm–Miller's upper bound (every colouring of the `21 × 21 × 21` grid has a monochromatic box),
the largest box-free cube now has side between 14 and 20.
-/

namespace OpenProblemsLab.BoxFree

/-! ## The colouring -/

/-- `rows14[x][y]`: bit `z` is the colour of cell `(x, y, z)`. -/
def rows14 : List (List Nat) := [
  [10922, 6604, 2921, 16256, 14351, 4826, 13081, 5461, 9779, 13462, 127, 2032, 11557, 3302],
  [9779, 10922, 3175, 10541, 254, 4064, 6731, 6604, 5461, 13208, 5842, 16129, 12319, 9652],
  [13462, 13208, 10922, 10033, 11684, 15875, 8255, 2921, 3175, 5461, 6350, 4699, 508, 8128],
  [127, 5842, 6350, 10922, 12700, 9398, 1016, 16256, 10541, 10033, 5461, 3683, 6985, 15367],
  [2032, 16129, 4699, 3683, 10922, 7366, 13970, 14351, 254, 11684, 12700, 5461, 9017, 2413],
  [11557, 12319, 508, 6985, 9017, 10922, 1651, 4826, 4064, 15875, 9398, 7366, 5461, 14732],
  [3302, 9652, 8128, 15367, 2413, 14732, 10922, 13081, 6731, 8255, 1016, 13970, 1651, 5461],
  [5461, 9779, 13462, 127, 2032, 11557, 3302, 10922, 6604, 2921, 16256, 14351, 4826, 13081],
  [6604, 5461, 13208, 5842, 16129, 12319, 9652, 9779, 10922, 3175, 10541, 254, 4064, 6731],
  [2921, 3175, 5461, 6350, 4699, 508, 8128, 13462, 13208, 10922, 10033, 11684, 15875, 8255],
  [16256, 10541, 10033, 5461, 3683, 6985, 15367, 127, 5842, 6350, 10922, 12700, 9398, 1016],
  [14351, 254, 11684, 12700, 5461, 9017, 2413, 2032, 16129, 4699, 3683, 10922, 7366, 13970],
  [4826, 4064, 15875, 9398, 7366, 5461, 14732, 11557, 12319, 508, 6985, 9017, 10922, 1651],
  [13081, 6731, 8255, 1016, 13970, 1651, 5461, 3302, 9652, 8128, 15367, 2413, 14732, 10922]]

/-- The row of x-plane `x` and y-line `y`, as a 14-bit number. -/
def row14 (x y : Nat) : Nat := (rows14.getD x []).getD y 0

/-- The colouring of the 14 × 14 × 14 grid. -/
def cube14 (x y z : Fin 14) : Bool := (row14 x y).testBit z

/-! ## The checker -/

/-- \`m\` has at most one bit set: it is \`0\` or a power of two \`2^k\` with \`k < 14\`. -/
def good14 (m : Nat) : Bool :=
  m == 0 || (List.range 14).any fun k => m == 2 ^ k

/-- Every pair of x-planes and every pair of y-lines passes both colour tests. -/
def check14 : Bool :=
  (List.range 14).all fun x₁ => (List.range 14).all fun x₂ =>
  (List.range 14).all fun y₁ => (List.range 14).all fun y₂ =>
    !(decide (x₁ < x₂) && decide (y₁ < y₂)) ||
      (good14 (row14 x₁ y₁ &&& row14 x₁ y₂ &&& row14 x₂ y₁ &&& row14 x₂ y₂) &&
       good14 (16383 ^^^ (row14 x₁ y₁ ||| row14 x₁ y₂ ||| row14 x₂ y₁ ||| row14 x₂ y₂)))

theorem check14_eq_true : check14 = true := by decide +kernel

/-! ## Soundness -/

theorem good_spec14 {m : Nat} (h : good14 m = true) {z₁ z₂ : Nat} (hlt : z₁ < z₂) :
    ¬ (m.testBit z₁ = true ∧ m.testBit z₂ = true) := by
  intro ⟨a, b⟩
  simp only [good14, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at h
  rcases h with h | ⟨k, _, h⟩
  · subst h; simp at a
  · subst h
    rw [Nat.testBit_two_pow] at a b
    have := of_decide_eq_true a
    have := of_decide_eq_true b
    omega

theorem testBit_16383 {z : Nat} (hz : z < 14) : (16383 : Nat).testBit z = true := by
  have : ∀ z, z < 14 → (16383 : Nat).testBit z = true := by decide
  exact this z hz

/-- The ordered case: `x₁ < x₂`, `y₁ < y₂`, `z₁ < z₂`. -/
theorem not_mono14_lt (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 14) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ < z₂) :
    ¬ MonoBox cube14 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rintro ⟨b, hb⟩
  have hc := check14_eq_true
  simp only [check14, List.all_eq_true, List.mem_range] at hc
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
  simp only [cube14] at e111 e112 e121 e122 e211 e212 e221 e222
  cases b with
  | true =>
    apply good_spec14 hA hz'
    simp [Nat.testBit_and, e111, e112, e121, e122, e211, e212, e221, e222]
  | false =>
    apply good_spec14 hO hz'
    simp [Nat.testBit_xor, Nat.testBit_or, testBit_16383 z₁.isLt, testBit_16383 z₂.isLt,
      e111, e112, e121, e122, e211, e212, e221, e222]

theorem not_mono14_z (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 14) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube14 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hz with h | h
  · exact not_mono14_lt _ _ _ _ _ _ hx hy h
  · exact fun m => not_mono14_lt _ _ _ _ _ _ hx hy h m.swap_z

theorem not_mono14_y (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 14) (hx : x₁ < x₂) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube14 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hy with h | h
  · exact not_mono14_z _ _ _ _ _ _ hx h hz
  · exact fun m => not_mono14_z _ _ _ _ _ _ hx h hz m.swap_y

/-- **Main theorem.** The 14 × 14 × 14 grid has a 2-colouring with no monochromatic box. -/
theorem cube14_boxFree : BoxFree cube14 := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
  rcases Fin.lt_or_lt_of_ne hx with h | h
  · exact not_mono14_y _ _ _ _ _ _ h hy hz
  · exact fun m => not_mono14_y _ _ _ _ _ _ h hy hz m.swap_x

/-- Hence the largest box-free cube has side at least 14 (and at most 20, by Alm–Miller). -/
theorem exists_boxFree_14 : ∃ c : Fin 14 → Fin 14 → Fin 14 → Bool, BoxFree c :=
  ⟨cube14, cube14_boxFree⟩

end OpenProblemsLab.BoxFree
