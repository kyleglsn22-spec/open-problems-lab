import Lab.BoxFree.Cube12

/-!
# A box-free 2-colouring of the 16 × 16 × 16 grid (and so of the 15 × 15 × 15 grid)

Same statement and checker as `Lab/BoxFree/Cube12.lean` (`MonoBox`, `BoxFree` are reused from there).
The colouring was found by the doubling construction of `explorer/box-free/doubling/`:
`c(x, y, z) = f(x mod 8, y mod 8, z mod 8) xor [x ≥ 8] xor [y ≥ 8] xor [z ≥ 8]`, where `f` is an
8 × 8 × 8 array with no 2 × 2 × 2 box on which `f` is affine over `𝔽₂`. The proof below does not use
that construction: the kernel checks every box of the explicit colouring directly (`decide +kernel`).
The same colouring is `explorer/box-free/cube16.txt`.
-/

namespace OpenProblemsLab.BoxFree.Cube16

open OpenProblemsLab.BoxFree

/-! ## The colouring -/

/-- `rows[x][y]`: bit `z` is the colour of cell `(x, y, z)`. -/
def rows : List (List Nat) := [
  [14535, 51255, 28050, 1275, 44625, 62475, 25245, 41310, 51000, 14280, 37485, 64260, 20910, 3060, 40290, 24225],
  [40545, 21165, 2295, 37230, 50235, 23970, 13515, 63495, 24990, 44370, 63240, 28305, 15300, 41565, 52020, 2040],
  [35190, 34425, 57375, 9180, 46410, 4335, 47685, 54060, 30345, 31110, 8160, 56355, 19125, 61200, 17850, 11475],
  [53295, 58140, 31365, 18870, 8415, 18105, 5100, 30090, 12240, 7395, 34170, 46665, 57120, 47430, 60435, 35445],
  [59925, 20400, 9945, 6885, 33660, 35955, 54825, 16575, 5610, 45135, 55590, 58650, 31875, 29580, 10710, 48960],
  [19635, 54570, 17340, 36720, 59670, 9690, 32895, 6630, 45900, 10965, 48195, 28815, 5865, 55845, 32640, 58905],
  [23460, 510, 43860, 15810, 39015, 26775, 3825, 13005, 42075, 65025, 21675, 49725, 26520, 38760, 61710, 52530],
  [765, 25755, 12750, 22440, 3570, 16065, 42840, 37995, 64770, 39780, 52785, 43095, 61965, 49470, 22695, 27540],
  [51000, 14280, 37485, 64260, 20910, 3060, 40290, 24225, 14535, 51255, 28050, 1275, 44625, 62475, 25245, 41310],
  [24990, 44370, 63240, 28305, 15300, 41565, 52020, 2040, 40545, 21165, 2295, 37230, 50235, 23970, 13515, 63495],
  [30345, 31110, 8160, 56355, 19125, 61200, 17850, 11475, 35190, 34425, 57375, 9180, 46410, 4335, 47685, 54060],
  [12240, 7395, 34170, 46665, 57120, 47430, 60435, 35445, 53295, 58140, 31365, 18870, 8415, 18105, 5100, 30090],
  [5610, 45135, 55590, 58650, 31875, 29580, 10710, 48960, 59925, 20400, 9945, 6885, 33660, 35955, 54825, 16575],
  [45900, 10965, 48195, 28815, 5865, 55845, 32640, 58905, 19635, 54570, 17340, 36720, 59670, 9690, 32895, 6630],
  [42075, 65025, 21675, 49725, 26520, 38760, 61710, 52530, 23460, 510, 43860, 15810, 39015, 26775, 3825, 13005],
  [64770, 39780, 52785, 43095, 61965, 49470, 22695, 27540, 765, 25755, 12750, 22440, 3570, 16065, 42840, 37995]]

/-- The row of x-plane `x` and y-line `y`, as a 16-bit number. -/
def row (x y : Nat) : Nat := (rows.getD x []).getD y 0

/-- The colouring of the 16 × 16 × 16 grid. -/
def cube16 (x y z : Fin 16) : Bool := (row x y).testBit z

/-! ## The checker -/

/-- \`m\` has at most one bit set: it is \`0\` or a power of two \`2^k\` with \`k < 16\`. -/
def good (m : Nat) : Bool :=
  m == 0 || (List.range 16).any fun k => m == 2 ^ k

/-- Every pair of x-planes and every pair of y-lines passes both colour tests. -/
def check : Bool :=
  (List.range 16).all fun x₁ => (List.range 16).all fun x₂ =>
  (List.range 16).all fun y₁ => (List.range 16).all fun y₂ =>
    !(decide (x₁ < x₂) && decide (y₁ < y₂)) ||
      (good (row x₁ y₁ &&& row x₁ y₂ &&& row x₂ y₁ &&& row x₂ y₂) &&
       good (65535 ^^^ (row x₁ y₁ ||| row x₁ y₂ ||| row x₂ y₁ ||| row x₂ y₂)))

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

theorem testBit_65535 {z : Nat} (hz : z < 16) : (65535 : Nat).testBit z = true := by
  have : ∀ z, z < 16 → (65535 : Nat).testBit z = true := by decide
  exact this z hz

/-- The ordered case: `x₁ < x₂`, `y₁ < y₂`, `z₁ < z₂`. -/
theorem not_mono_lt (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 16) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ < z₂) :
    ¬ MonoBox cube16 x₁ x₂ y₁ y₂ z₁ z₂ := by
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
  simp only [cube16] at e111 e112 e121 e122 e211 e212 e221 e222
  cases b with
  | true =>
    apply good_spec hA hz'
    simp [Nat.testBit_and, e111, e112, e121, e122, e211, e212, e221, e222]
  | false =>
    apply good_spec hO hz'
    simp [Nat.testBit_xor, Nat.testBit_or, testBit_65535 z₁.isLt, testBit_65535 z₂.isLt,
      e111, e112, e121, e122, e211, e212, e221, e222]

theorem not_mono_z (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 16) (hx : x₁ < x₂) (hy : y₁ < y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube16 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hz with h | h
  · exact not_mono_lt _ _ _ _ _ _ hx hy h
  · exact fun m => not_mono_lt _ _ _ _ _ _ hx hy h m.swap_z

theorem not_mono_y (x₁ x₂ y₁ y₂ z₁ z₂ : Fin 16) (hx : x₁ < x₂) (hy : y₁ ≠ y₂) (hz : z₁ ≠ z₂) :
    ¬ MonoBox cube16 x₁ x₂ y₁ y₂ z₁ z₂ := by
  rcases Fin.lt_or_lt_of_ne hy with h | h
  · exact not_mono_z _ _ _ _ _ _ hx h hz
  · exact fun m => not_mono_z _ _ _ _ _ _ hx h hz m.swap_y

/-- **Main theorem.** The 16 × 16 × 16 grid has a 2-colouring with no monochromatic box. -/
theorem cube16_boxFree : BoxFree cube16 := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
  rcases Fin.lt_or_lt_of_ne hx with h | h
  · exact not_mono_y _ _ _ _ _ _ h hy hz
  · exact fun m => not_mono_y _ _ _ _ _ _ h hy hz m.swap_x

/-- Hence the largest box-free cube has side at least 16 (and at most 20, by Alm–Miller). -/
theorem exists_boxFree_16 : ∃ c : Fin 16 → Fin 16 → Fin 16 → Bool, BoxFree c :=
  ⟨cube16, cube16_boxFree⟩


/-- Restricting a box-free colouring to a smaller grid keeps it box-free. -/
theorem BoxFree.restrict {n m : Nat} (h : m ≤ n) {c : Fin n → Fin n → Fin n → Bool} (hc : BoxFree c) :
    BoxFree (fun x y z : Fin m => c (Fin.castLE h x) (Fin.castLE h y) (Fin.castLE h z)) := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz ⟨b, hb⟩
  have inj : ∀ a a' : Fin m, a ≠ a' → Fin.castLE h a ≠ Fin.castLE h a' := fun a a' ha e =>
    ha (Fin.ext (by simpa [Fin.ext_iff] using e))
  refine hc _ _ _ _ _ _ (inj _ _ hx) (inj _ _ hy) (inj _ _ hz) ⟨b, ?_⟩
  intro x y z hx' hy' hz'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
    simp_all

/-- The 15 × 15 × 15 grid also has a box-free 2-colouring. -/
theorem exists_boxFree_15 : ∃ c : Fin 15 → Fin 15 → Fin 15 → Bool, BoxFree c :=
  ⟨_, BoxFree.restrict (by decide) cube16_boxFree⟩

end OpenProblemsLab.BoxFree.Cube16
