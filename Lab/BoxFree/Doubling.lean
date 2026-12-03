import Lab.BoxFree.Cube12

/-!
# The doubling lemma for box-free cubes

Let `f : [k]³ → 𝔽₂` be such that on no box `{x₁,x₂} × {y₁,y₂} × {z₁,z₂}` (with `x₁ ≠ x₂`,
`y₁ ≠ y₂`, `z₁ ≠ z₂`) is `f` affine over `𝔽₂`, i.e. of the form `a + b·i + c·j + d·l` in the
box coordinates `i, j, l ∈ {0, 1}`. Put `h(x) = [x ≥ k]` and

  `c(x, y, z) = f(x mod k, y mod k, z mod k) + h(x) + h(y) + h(z)`  on `[2k]³`.

Then `c` is box-free (`double_boxFree`). This is the proof sketch of
`explorer/box-free/doubling/README.md`, for every `k ≥ 1`.
-/

namespace OpenProblemsLab.BoxFree

/-- `f` is affine over `𝔽₂` on the box `{x₁,x₂} × {y₁,y₂} × {z₁,z₂}`: there are `a b c d` with
`f (x_i) (y_j) (z_l) = a + b·i + c·j + d·l` where `x_0 = x₁`, `x_1 = x₂`, etc. -/
def AffineOn {k : Nat} (f : Fin k → Fin k → Fin k → Bool) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin k) : Prop :=
  ∃ a b c d : Bool, ∀ i j l : Bool,
    f (if i then x₂ else x₁) (if j then y₂ else y₁) (if l then z₂ else z₁) =
      xor a (xor (b && i) (xor (c && j) (d && l)))

/-- The doubled colouring of `[2k]³`. -/
def double {k : Nat} (hk : 0 < k) (f : Fin k → Fin k → Fin k → Bool) (x y z : Fin (2 * k)) : Bool :=
  xor (f ⟨x.val % k, Nat.mod_lt _ hk⟩ ⟨y.val % k, Nat.mod_lt _ hk⟩ ⟨z.val % k, Nat.mod_lt _ hk⟩)
    (xor (decide (k ≤ x.val)) (xor (decide (k ≤ y.val)) (decide (k ≤ z.val))))

/-- Two distinct points of `[2k]` with the same residue mod `k` lie in different halves. -/
theorem half_ne {k : Nat} (x₁ x₂ : Fin (2 * k)) (hne : x₁ ≠ x₂)
    (hmod : x₁.val % k = x₂.val % k) : decide (k ≤ x₁.val) ≠ decide (k ≤ x₂.val) := by
  have hk : 0 < k := by
    have := x₁.isLt; omega
  have key : ∀ x : Nat, x < 2 * k → x % k = if x < k then x else x - k := by
    intro x hx
    by_cases h : x < k
    · simp [Nat.mod_eq_of_lt h, h]
    · have h2 : x - k < k := by omega
      rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2]
  have h1 := key _ x₁.isLt
  have h2 := key _ x₂.isLt
  have hv : x₁.val ≠ x₂.val := fun h => hne (Fin.ext h)
  rw [h1, h2] at hmod
  by_cases a : x₁.val < k <;> by_cases b : x₂.val < k <;> simp [a, b] at hmod <;> simp <;> omega

/-- Boolean bookkeeping for the three "same residue" cases. -/
theorem bool_cancel : ∀ u p q s t b : Bool,
    xor u (xor p (xor s t)) = b → xor u (xor q (xor s t)) = b → p = q := by decide

theorem bool_cancel' : ∀ u p q s t b : Bool,
    xor u (xor p (xor q t)) = b → xor u (xor p (xor s t)) = b → q = s := by decide

theorem bool_cancel'' : ∀ u p q s t b : Bool,
    xor u (xor p (xor q s)) = b → xor u (xor p (xor q t)) = b → s = t := by decide

/-- Boolean bookkeeping for the final affine step. -/
theorem bool_affine : ∀ u b p1 p2 q1 q2 s1 s2 i j l : Bool,
    xor u (xor (if i then p2 else p1) (xor (if j then q2 else q1) (if l then s2 else s1))) = b →
    u = xor (xor b (xor p1 (xor q1 s1)))
      (xor (xor p1 p2 && i) (xor (xor q1 q2 && j) (xor s1 s2 && l))) := by decide

/-- **Doubling lemma.** If `f` is affine on no box of `[k]³`, then the doubled colouring of `[2k]³`
has no monochromatic box. -/
theorem double_boxFree {k : Nat} (hk : 0 < k) (f : Fin k → Fin k → Fin k → Bool)
    (hf : ∀ x₁ x₂ y₁ y₂ z₁ z₂ : Fin k, x₁ ≠ x₂ → y₁ ≠ y₂ → z₁ ≠ z₂ → ¬ AffineOn f x₁ x₂ y₁ y₂ z₁ z₂) :
    BoxFree (double hk f) := by
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz ⟨b, hb⟩
  -- the colour at the corner `(x_i, y_j, z_l)`
  have key : ∀ i j l : Bool,
      double hk f (if i then x₂ else x₁) (if j then y₂ else y₁) (if l then z₂ else z₁) = b := by
    intro i j l
    apply hb
    · cases i <;> simp
    · cases j <;> simp
    · cases l <;> simp
  let r : Fin (2 * k) → Fin k := fun x => ⟨x.val % k, Nat.mod_lt _ hk⟩
  have hdef : ∀ x y z : Fin (2 * k), double hk f x y z =
      xor (f (r x) (r y) (r z)) (xor (decide (k ≤ x.val)) (xor (decide (k ≤ y.val)) (decide (k ≤ z.val)))) :=
    fun _ _ _ => rfl
  -- residues must be distinct in each coordinate
  have hrx : r x₁ ≠ r x₂ := by
    intro h
    have hm : x₁.val % k = x₂.val % k := congrArg Fin.val h
    apply half_ne x₁ x₂ hx hm
    have e1 := key false false false
    have e2 := key true false false
    simp only [hdef, Bool.false_eq_true, if_false, if_true] at e1 e2
    have : r x₁ = r x₂ := h
    rw [this] at e1
    exact bool_cancel _ _ _ _ _ _ e1 e2
  have hry : r y₁ ≠ r y₂ := by
    intro h
    have hm : y₁.val % k = y₂.val % k := congrArg Fin.val h
    apply half_ne y₁ y₂ hy hm
    have e1 := key false false false
    have e2 := key false true false
    simp only [hdef, Bool.false_eq_true, if_false, if_true] at e1 e2
    have : r y₁ = r y₂ := h
    rw [this] at e1
    exact bool_cancel' _ _ _ _ _ _ e1 e2
  have hrz : r z₁ ≠ r z₂ := by
    intro h
    have hm : z₁.val % k = z₂.val % k := congrArg Fin.val h
    apply half_ne z₁ z₂ hz hm
    have e1 := key false false false
    have e2 := key false false true
    simp only [hdef, Bool.false_eq_true, if_false, if_true] at e1 e2
    have : r z₁ = r z₂ := h
    rw [this] at e1
    exact bool_cancel'' _ _ _ _ _ _ e1 e2
  -- so `f` is affine on the residue box: contradiction
  apply hf (r x₁) (r x₂) (r y₁) (r y₂) (r z₁) (r z₂) hrx hry hrz
  refine ⟨xor b (xor (decide (k ≤ x₁.val)) (xor (decide (k ≤ y₁.val)) (decide (k ≤ z₁.val)))),
    xor (decide (k ≤ x₁.val)) (decide (k ≤ x₂.val)),
    xor (decide (k ≤ y₁.val)) (decide (k ≤ y₂.val)),
    xor (decide (k ≤ z₁.val)) (decide (k ≤ z₂.val)), ?_⟩
  intro i j l
  have e := key i j l
  have hxi : r (if i then x₂ else x₁) = if i then r x₂ else r x₁ := by cases i <;> rfl
  have hyj : r (if j then y₂ else y₁) = if j then r y₂ else r y₁ := by cases j <;> rfl
  have hzl : r (if l then z₂ else z₁) = if l then r z₂ else r z₁ := by cases l <;> rfl
  rw [hdef, hxi, hyj, hzl] at e
  have hX : decide (k ≤ (if i then x₂ else x₁).val) = if i then decide (k ≤ x₂.val) else decide (k ≤ x₁.val) := by
    cases i <;> rfl
  have hY : decide (k ≤ (if j then y₂ else y₁).val) = if j then decide (k ≤ y₂.val) else decide (k ≤ y₁.val) := by
    cases j <;> rfl
  have hZ : decide (k ≤ (if l then z₂ else z₁).val) = if l then decide (k ≤ z₂.val) else decide (k ≤ z₁.val) := by
    cases l <;> rfl
  rw [hX, hY, hZ] at e
  exact bool_affine _ _ _ _ _ _ _ _ _ _ _ e

end OpenProblemsLab.BoxFree
