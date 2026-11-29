import Lab.NCI.PG.Plane

/-!
# The counting argument for `PG(2,61)`

At a crossing node `T = A ⊔ B` (`Plane.lean`) all of `A`, `B`, `T` are admissible. Each secant of `A` needs a
marked point of `A`, each secant of `B` a marked point of `B`, and each line meeting both `A` and `B` in exactly
one point a marked point of `T`. Each point is marked for at most 12 lines, so the marked points of `A` pay for at
most `12|A|` lines and those of `B` for at most `12|B|`. A *template* is a per-line inequality
`z₁[x ≥ 2] + z₂[y ≥ 2] + z₃ f(x,y) ≥ u₀ + u₁ x + u₂ x(x-1) + u₃ y + u₄ y(y-1) + u₅ xy` (`x = |A ∩ l|`,
`y = |B ∩ l|`, `f(x,y) = [x ≥ 2] + [y ≥ 2] + [x = y = 1]`), checked on all `x + y ≤ 62`. Summing it over the
3783 lines and using the incidence identities gives an inequality in `|A|` and `|B|` alone (`key`). For every
pair of sizes a crossing node can have, one of four templates makes it fail (`all_excl`).
-/

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

namespace Lab.NCI.PG

open Finset Line

/-! ### Incidence identities -/

lemma sum_trace (T : Finset Pt) : ∑ l : Line, (trace T l).card = 62 * T.card := by
  simp only [trace, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, card_lines_through, Finset.sum_const, smul_eq_mul]
  ring

lemma sum_trace_pairs (T : Finset Pt) :
    ∑ l : Line, ((trace T l).card * ((trace T l).card - 1)) = T.card * (T.card - 1) := by
  have h1 : ∀ l, (trace T l).card * ((trace T l).card - 1) = (trace T l).offDiag.card := by
    intro l; rw [Finset.offDiag_card, Nat.mul_sub_one]
  have h2 : T.card * (T.card - 1) = T.offDiag.card := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  simp_rw [h1, h2]
  have h3 : ∀ l, (trace T l).offDiag = T.offDiag.filter (fun z => l.On z.1 ∧ l.On z.2) := by
    intro l; ext z; simp [trace, Finset.mem_offDiag]; tauto
  simp_rw [h3, Finset.card_filter]
  rw [Finset.sum_comm]
  have h4 : ∀ z ∈ T.offDiag, (∑ l : Line, if l.On z.1 ∧ l.On z.2 then 1 else 0) = 1 := by
    intro z hz
    rw [← Finset.card_filter]
    exact card_lines_through_two z.1 z.2 (Finset.mem_offDiag.mp hz).2.2
  rw [Finset.sum_congr rfl h4]; simp

lemma sum_trace_cross (A B : Finset Pt) (hd : Disjoint A B) :
    ∑ l : Line, (trace A l).card * (trace B l).card = A.card * B.card := by
  have h1 : ∀ l, (trace A l).card * (trace B l).card =
      ((A ×ˢ B).filter (fun z => l.On z.1 ∧ l.On z.2)).card := by
    intro l
    rw [← Finset.card_product]
    congr 1; ext z; simp [trace, Finset.mem_product]; tauto
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm]
  have h4 : ∀ z ∈ A ×ˢ B, (∑ l : Line, if l.On z.1 ∧ l.On z.2 then 1 else 0) = 1 := by
    intro z hz
    rw [Finset.mem_product] at hz
    rw [← Finset.card_filter]
    exact card_lines_through_two z.1 z.2 (fun e => Finset.disjoint_left.mp hd hz.1 (e ▸ hz.2))
  rw [Finset.sum_congr rfl h4]; simp

/-- The points of `T` on `l` marked for `l`. -/
def mk (T : Finset Pt) (l : Line) : Finset Pt := T.filter (fun q => l.On q ∧ l.Marked q)

lemma sum_mk_le (T : Finset Pt) : ∑ l : Line, (mk T l).card ≤ 12 * T.card := by
  simp only [mk, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ q ∈ T, ∑ l : Line, (if l.On q ∧ l.Marked q then 1 else 0)
      = ∑ q ∈ T, (markers q).card := by
        apply Finset.sum_congr rfl; intro q _; rw [markers, Finset.card_filter]
    _ ≤ ∑ _q ∈ T, 12 := Finset.sum_le_sum (fun q _ => card_markers_le q)
    _ = 12 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma trace_add_le (A B : Finset Pt) (hd : Disjoint A B) (l : Line) :
    (trace A l).card + (trace B l).card ≤ 62 := by
  unfold trace
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd), ← card_points_on l]
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_union, Finset.mem_filter] at hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hq with h | h <;> exact h.2

lemma one_le_mk {T : Finset Pt} (hT : Admissible T) {l : Line} (h : 2 ≤ (trace T l).card) :
    1 ≤ (mk T l).card := by
  obtain ⟨q, hq, h1, h2⟩ := hT l h
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, h1, h2⟩⟩

lemma one_le_mk_union {A B : Finset Pt} (hd : Disjoint A B) (hU : Admissible (A ∪ B)) {l : Line}
    (h1 : (trace A l).card = 1) (h2 : (trace B l).card = 1) : 1 ≤ (mk A l).card + (mk B l).card := by
  have h : 2 ≤ (trace (A ∪ B) l).card := by
    rw [trace, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hd)]
    simp only [trace] at h1 h2; omega
  obtain ⟨q, hq, hq1, hq2⟩ := hU l h
  rcases Finset.mem_union.mp hq with hq | hq
  · have : 0 < (mk A l).card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩⟩
    omega
  · have : 0 < (mk B l).card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1, hq2⟩⟩
    omega

/-! ### Templates -/

/-- A per-line template (see the module docstring). -/
structure Tmpl where
  (z1 z2 z3 : ℕ)
  (u0 u1 u2 u3 u4 u5 : ℤ)

/-- `f(x,y) = [x ≥ 2] + [y ≥ 2] + [x = y = 1]`. -/
def fval (x y : ℕ) : ℕ :=
  (if 2 ≤ x then 1 else 0) + (if 2 ≤ y then 1 else 0) + (if x = 1 ∧ y = 1 then 1 else 0)

namespace Tmpl

/-- Left side of the template. -/
def lhs (t : Tmpl) (x y : ℕ) : ℤ :=
  t.z1 * (if 2 ≤ x then 1 else 0) + t.z2 * (if 2 ≤ y then 1 else 0) + t.z3 * (fval x y : ℤ)

/-- Right side of the template. -/
def rhs (t : Tmpl) (x y : ℕ) : ℤ :=
  t.u0 + t.u1 * x + t.u2 * ((x : ℤ) * ((x : ℤ) - 1)) + t.u3 * y + t.u4 * ((y : ℤ) * ((y : ℤ) - 1)) +
    t.u5 * ((x : ℤ) * y)

/-- The template holds on every `x + y ≤ 62` (checked by evaluation). -/
def goodB (t : Tmpl) : Bool :=
  (List.range 63).all fun x => (List.range 63).all fun y =>
    decide (62 < x + y) || decide (t.rhs x y ≤ t.lhs x y)

lemma good (t : Tmpl) (h : t.goodB = true) (x y : ℕ) (hxy : x + y ≤ 62) : t.rhs x y ≤ t.lhs x y := by
  simp only [goodB, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h x (by omega) y (by omega) with h | h
  · omega
  · exact h

/-- The summed right side, as a function of `a = |A|` and `b = |B|`. -/
def total (t : Tmpl) (a b : ℕ) : ℤ :=
  3783 * t.u0 + 62 * t.u1 * a + t.u2 * ((a : ℤ) * ((a : ℤ) - 1)) + 62 * t.u3 * b +
    t.u4 * ((b : ℤ) * ((b : ℤ) - 1)) + t.u5 * ((a : ℤ) * b)

/-- The marking budget. -/
def budget (t : Tmpl) (a b : ℕ) : ℤ := 12 * (((t.z1 + t.z3) * a + (t.z2 + t.z3) * b : ℕ) : ℤ)

end Tmpl

lemma cast_pred (n : ℕ) : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  cases n <;> simp

/-- Summing a template over all lines at a crossing node. -/
lemma key (A B : Finset Pt) (hd : Disjoint A B) (hA : Admissible A) (hB : Admissible B)
    (hU : Admissible (A ∪ B)) (t : Tmpl) (ht : t.goodB = true) :
    t.total A.card B.card ≤ t.budget A.card B.card := by
  set x := fun l => (trace A l).card
  set y := fun l => (trace B l).card
  have hline : ∀ l : Line, t.rhs (x l) (y l) ≤
      ((t.z1 + t.z3 : ℕ) : ℤ) * (mk A l).card + ((t.z2 + t.z3 : ℕ) : ℤ) * (mk B l).card := by
    intro l
    refine (t.good ht _ _ (trace_add_le A B hd l)).trans ?_
    have ha : ((if 2 ≤ x l then 1 else 0 : ℕ) : ℤ) ≤ (mk A l).card := by
      split_ifs with h
      · exact_mod_cast one_le_mk hA h
      · simp
    have hb : ((if 2 ≤ y l then 1 else 0 : ℕ) : ℤ) ≤ (mk B l).card := by
      split_ifs with h
      · exact_mod_cast one_le_mk hB h
      · simp
    have hf : (fval (x l) (y l) : ℤ) ≤ (mk A l).card + (mk B l).card := by
      by_cases h11 : x l = 1 ∧ y l = 1
      · have := one_le_mk_union hd hU h11.1 h11.2
        simp only [fval, h11.1, h11.2, and_self, if_true]; push_cast; exact_mod_cast this
      · have e : fval (x l) (y l) = (if 2 ≤ x l then 1 else 0) + (if 2 ≤ y l then 1 else 0) := by
          simp [fval, h11]
        rw [e]; push_cast; push_cast at ha hb; linarith
    have z1 : (0 : ℤ) ≤ t.z1 := Int.natCast_nonneg _
    have z2 : (0 : ℤ) ≤ t.z2 := Int.natCast_nonneg _
    have z3 : (0 : ℤ) ≤ t.z3 := Int.natCast_nonneg _
    push_cast at ha hb
    calc t.lhs (x l) (y l) ≤ t.z1 * ((mk A l).card : ℤ) + t.z2 * ((mk B l).card : ℤ) +
          t.z3 * (((mk A l).card : ℤ) + (mk B l).card) := by
          simp only [Tmpl.lhs]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha z1)
            (mul_le_mul_of_nonneg_left hb z2)) (mul_le_mul_of_nonneg_left hf z3)
      _ = _ := by push_cast; ring
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ (univ : Finset Line)) => hline l)
  have eL : ∑ l : Line, t.rhs (x l) (y l) = t.total A.card B.card := by
    have e1 : (∑ l : Line, ((x l : ℕ) : ℤ)) = 62 * A.card := by exact_mod_cast sum_trace A
    have e2 : (∑ l : Line, ((y l : ℕ) : ℤ)) = 62 * B.card := by exact_mod_cast sum_trace B
    have e3 : (∑ l : Line, ((x l : ℤ) * ((x l : ℤ) - 1))) = (A.card : ℤ) * ((A.card : ℤ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) (sum_trace_pairs A)
      simp only [Nat.cast_sum, cast_pred] at this; exact this
    have e4 : (∑ l : Line, ((y l : ℤ) * ((y l : ℤ) - 1))) = (B.card : ℤ) * ((B.card : ℤ) - 1) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) (sum_trace_pairs B)
      simp only [Nat.cast_sum, cast_pred] at this; exact this
    have e5 : (∑ l : Line, ((x l : ℤ) * (y l : ℤ))) = (A.card : ℤ) * B.card := by
      exact_mod_cast sum_trace_cross A B hd
    simp only [Tmpl.rhs, Tmpl.total, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, card_line, e1, e2, e3, e4, e5, nsmul_eq_mul]
    push_cast; ring
  have eR : ∑ l : Line, (((t.z1 + t.z3 : ℕ) : ℤ) * (mk A l).card + ((t.z2 + t.z3 : ℕ) : ℤ) * (mk B l).card)
      ≤ t.budget A.card B.card := by
    have h1 : (∑ l : Line, ((mk A l).card : ℤ)) ≤ 12 * A.card := by exact_mod_cast sum_mk_le A
    have h2 : (∑ l : Line, ((mk B l).card : ℤ)) ≤ 12 * B.card := by exact_mod_cast sum_mk_le B
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Tmpl.budget]
    have z1 : (0 : ℤ) ≤ ((t.z1 + t.z3 : ℕ) : ℤ) := Int.natCast_nonneg _
    have z2 : (0 : ℤ) ≤ ((t.z2 + t.z3 : ℕ) : ℤ) := Int.natCast_nonneg _
    calc _ ≤ ((t.z1 + t.z3 : ℕ) : ℤ) * (12 * A.card) + ((t.z2 + t.z3 : ℕ) : ℤ) * (12 * B.card) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 z1) (mul_le_mul_of_nonneg_left h2 z2)
      _ = _ := by push_cast; ring
  rw [eL] at hsum
  exact hsum.trans eR

/-! ### The four templates and the final check -/

/-- The templates (from exact rational LP certificates, scaled to integers). -/
def tmpls : List Tmpl := [
  ⟨0, 0, 54, -28, 28, -9, 28, -9, 8⟩,
  ⟨1482, 0, 4446, -2496, 2496, -494, 2496, -741, 456⟩,
  ⟨6, 0, 18, -16, 16, -2, 16, -3, -4⟩,
  ⟨6, 0, 6, -8, 8, -1, 8, -3, -2⟩]

lemma tmpls_good : ∀ t ∈ tmpls, t.goodB = true := by decide +kernel

/-- Some template rules out the sizes `(a, b)`. -/
def exclB (a b : ℕ) : Bool := tmpls.any fun t => decide (t.budget a b < t.total a b)

lemma all_excl : ∀ a < 146, ∀ b < a + 1, 146 ≤ a + b → exclB a b = true := by decide +kernel

/-- **Main theorem.** The marked plane `PG(2,61)` admits no winning plane da-tree. -/
theorem no_winning_plane_tree (P : PTree) : ¬ P.Winning := by
  rintro ⟨hv, ha, hroot⟩
  obtain ⟨A, B, hd, hA, hB, hU, hba, hak, hk⟩ := PTree.crossing 146 (by norm_num) P hv ha
    (by rw [hroot, Finset.card_univ]; simp [ZMod.card])
  have := all_excl A.card hak B.card (by omega) hk
  obtain ⟨t, ht, hlt⟩ := List.any_eq_true.mp this
  have := key A B hd hA hB hU t (tmpls_good t ht)
  simp only [decide_eq_true_eq] at hlt
  exact absurd this (not_le.mpr hlt)

end Lab.NCI.PG
