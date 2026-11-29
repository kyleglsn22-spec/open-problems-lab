import Mathlib

/-!
# The marked affine plane `AG(2,79)` admits no winning plane da-tree

Wilhelm (arXiv:2608.27416, §4) reduces the Non-Cancelling Intersections conjecture for his lattice
`P_{p,𝔪}` to *plane da-trees*: binary trees whose leaves are single points (or `∅`) of `F_p²` and whose
internal nodes are disjoint unions or nested differences. Such a tree is *winning* if every node's point
set is *admissible* (each line meeting it in at least two points contains one of its points marked for
that line) and the root is the whole plane.

Here `p = 79` and the marking is explicit:
* the line `y = a x + b` marks the 13 points with `(x - a) mod 79 ∈ {0, …, 12}`;
* the line `x = c` marks the 13 points with `y ∈ {0, …, 12}`.

Main result: `no_winning_plane_tree`. The proof:
1. (window) a winning tree has an admissible node with `161 ≤ |T| ≤ 320`;
2. (secant bound) an admissible `T` has at most `14 |T|` secant lines, since every point is marked for at most 14
   lines;
3. (counting) `t(t-1)·#secants ≥ 160 t |T| - 12640 t - |T|(|T|-1)` for every `t`, from the incidence identities
   `∑ j_ℓ = 80 |T|` and `∑ j_ℓ (j_ℓ - 1) = |T|(|T|-1)`;
4. the two bounds clash for `t = 3, 4, 5` on the whole window.
-/

set_option linter.constructorNameAsVariable false

namespace Lab.NCI

instance : Fact (Nat.Prime 79) := ⟨by norm_num⟩

/-- The field `F_79`. -/
abbrev F := ZMod 79

/-- Points of the affine plane. -/
abbrev Pt := F × F

/-- Lines of `AG(2,79)`: `nv a b` is `y = a x + b`, `v c` is `x = c`. -/
inductive Line
  | nv (a b : F)
  | v (c : F)
  deriving DecidableEq, Fintype

namespace Line

/-- Incidence. -/
def On : Line → Pt → Prop
  | nv a b, q => q.2 = a * q.1 + b
  | v c, q => q.1 = c

@[simp] lemma on_nv (a b : F) (q : Pt) : (nv a b).On q ↔ q.2 = a * q.1 + b := Iff.rfl
@[simp] lemma on_v (c : F) (q : Pt) : (v c).On q ↔ q.1 = c := Iff.rfl

instance : DecidableRel On := fun l q => by cases l <;> simp only [on_nv, on_v] <;> infer_instance

/-- The explicit marking. -/
def Marked : Line → Pt → Prop
  | nv a _, q => (q.1 - a).val < 13
  | v _, q => q.2.val < 13

@[simp] lemma marked_nv (a b : F) (q : Pt) : (nv a b).Marked q ↔ (q.1 - a).val < 13 := Iff.rfl
@[simp] lemma marked_v (c : F) (q : Pt) : (v c).Marked q ↔ q.2.val < 13 := Iff.rfl

instance : DecidableRel Marked := fun l q => by
  cases l <;> simp only [marked_nv, marked_v] <;> infer_instance

/-- `Line ≃ F² ⊕ F`. -/
def equivSum : Line ≃ (F × F) ⊕ F where
  toFun l := match l with | nv a b => Sum.inl (a, b) | v c => Sum.inr c
  invFun s := match s with | Sum.inl (a, b) => nv a b | Sum.inr c => v c
  left_inv l := by cases l <;> rfl
  right_inv s := by rcases s with ⟨a, b⟩ | c <;> rfl

lemma card_line : Fintype.card Line = 6320 := by
  rw [Fintype.card_congr equivSum]; simp [ZMod.card]

end Line

open Line

/-- The trace of a line on `T`. -/
def trace (T : Finset Pt) (l : Line) : Finset Pt := T.filter (fun q => l.On q)

/-- `T` is admissible: every line meeting `T` in at least two points contains a point of `T` marked for it. -/
def Admissible (T : Finset Pt) : Prop :=
  ∀ l : Line, 2 ≤ (trace T l).card → ∃ q ∈ T, l.On q ∧ l.Marked q

/-! ### Plane da-trees -/

/-- Plane da-trees (Wilhelm, Definition 4.1). `leaf none` is the `∅` leaf. -/
inductive PTree
  | leaf : Option Pt → PTree
  | plus : PTree → PTree → PTree
  | minus : PTree → PTree → PTree

namespace PTree

/-- The state of a node (the side conditions are recorded separately in `Valid`). -/
def state : PTree → Finset Pt
  | leaf none => ∅
  | leaf (some q) => {q}
  | plus l r => l.state ∪ r.state
  | minus l r => l.state \ r.state

/-- The side conditions of Definition 4.1: disjoint unions and nested differences. -/
def Valid : PTree → Prop
  | leaf _ => True
  | plus l r => l.Valid ∧ r.Valid ∧ Disjoint l.state r.state
  | minus l r => l.Valid ∧ r.Valid ∧ r.state ⊆ l.state

/-- Every node of the tree has an admissible state. -/
def AllAdm : PTree → Prop
  | leaf q => Admissible (leaf q).state
  | plus l r => Admissible (plus l r).state ∧ l.AllAdm ∧ r.AllAdm
  | minus l r => Admissible (minus l r).state ∧ l.AllAdm ∧ r.AllAdm

/-- A winning plane da-tree. -/
def Winning (D : PTree) : Prop := D.Valid ∧ D.AllAdm ∧ D.state = Finset.univ

lemma allAdm_self : ∀ D : PTree, D.AllAdm → Admissible D.state
  | leaf _, h => h
  | plus _ _, h => h.1
  | minus _ _, h => h.1

/-- Window lemma (Wilhelm's Lemma 4.2 with `2p` replaced by any `k ≥ 2`). -/
lemma window (k : ℕ) (hk : 2 ≤ k) :
    ∀ D : PTree, D.Valid → D.AllAdm → k ≤ D.state.card →
      ∃ T : Finset Pt, Admissible T ∧ k ≤ T.card ∧ T.card ≤ 2 * k - 2
  | leaf none, _, _, h => by simp [state] at h; omega
  | leaf (some q), _, _, h => by simp [state] at h; omega
  | plus l r, hv, ha, h => by
      obtain ⟨hl, hr, hd⟩ := hv
      have hc : (plus l r).state.card = l.state.card + r.state.card := by
        simp only [state]; exact Finset.card_union_of_disjoint hd
      by_cases h1 : k ≤ l.state.card
      · exact window k hk l hl ha.2.1 h1
      by_cases h2 : k ≤ r.state.card
      · exact window k hk r hr ha.2.2 h2
      exact ⟨_, ha.1, h, by omega⟩
  | minus l r, hv, ha, h => by
      obtain ⟨hl, _, _⟩ := hv
      have : (minus l r).state.card ≤ l.state.card := by
        simp only [state]; exact Finset.card_le_card Finset.sdiff_subset
      exact window k hk l hl ha.2.1 (by omega)

end PTree

/-! ### Incidences -/

/-- The lines through a point. -/
lemma lines_through (q : Pt) :
    (Finset.univ.filter (fun l : Line => l.On q)) =
      (Finset.univ.image (fun a : F => Line.nv a (q.2 - a * q.1))) ∪ {Line.v q.1} := by
  ext l
  cases l with
  | nv a b =>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, on_nv, Finset.mem_union,
      Finset.mem_image, Finset.mem_singleton, reduceCtorEq, or_false, Line.nv.injEq]
    constructor
    · intro h; exact ⟨a, rfl, by rw [h]; ring⟩
    · rintro ⟨a', rfl, rfl⟩; ring
  | v c =>
    simp [eq_comm]

lemma card_lines_through (q : Pt) : (Finset.univ.filter (fun l : Line => l.On q)).card = 80 := by
  rw [lines_through, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective]
    · simp [ZMod.card]
    · intro a a' h
      simp only [Line.nv.injEq] at h
      exact h.1
  · simp [Finset.disjoint_left]

/-- Two distinct points lie on exactly one line. -/
lemma card_lines_through_two (q q' : Pt) (h : q ≠ q') :
    (Finset.univ.filter (fun l : Line => l.On q ∧ l.On q')).card = 1 := by
  obtain ⟨x, y⟩ := q
  obtain ⟨x', y'⟩ := q'
  rw [Finset.card_eq_one]
  by_cases hx : x = x'
  · subst hx
    refine ⟨Line.v x, ?_⟩
    ext l
    cases l with
    | nv a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, on_nv, Finset.mem_singleton,
        reduceCtorEq, iff_false, not_and]
      intro h1 h2; exact h (by rw [h1, h2])
    | v c => simp [eq_comm]
  · have hne : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    refine ⟨Line.nv ((y' - y) / (x' - x)) (y - (y' - y) / (x' - x) * x), ?_⟩
    ext l
    cases l with
    | nv a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, on_nv, Finset.mem_singleton,
        Line.nv.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        have ha : a = (y' - y) / (x' - x) := by
          rw [eq_div_iff hne, h1, h2]; ring
        subst ha
        exact ⟨rfl, by linear_combination -h1⟩
      · rintro ⟨rfl, rfl⟩
        constructor
        · ring
        · field_simp; ring
    | v c =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, on_nv, Finset.mem_singleton,
        reduceCtorEq, iff_false, not_and]
      intro h1 h2; exact hx (h1.trans h2.symm)

/-- `∑_ℓ |T ∩ ℓ| = 80 |T|`. -/
lemma sum_trace (T : Finset Pt) : ∑ l : Line, (trace T l).card = 80 * T.card := by
  simp only [trace, Finset.card_filter]
  rw [Finset.sum_comm]
  simp only [← Finset.card_filter, card_lines_through, Finset.sum_const, smul_eq_mul]
  ring

/-- `∑_ℓ |T ∩ ℓ| (|T ∩ ℓ| - 1) = |T| (|T| - 1)` (ordered pairs of distinct points). -/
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

/-! ### The marking: every point is marked for at most 14 lines -/

/-- Lines marking the point `q` (and passing through it). -/
def markers (q : Pt) : Finset Line := Finset.univ.filter (fun l => l.On q ∧ l.Marked q)

lemma markers_subset (q : Pt) :
    markers q ⊆ ((Finset.range 13).image
      (fun i : ℕ => Line.nv (q.1 - (i : F)) (q.2 - (q.1 - (i : F)) * q.1))) ∪ {Line.v q.1} := by
  intro l hl
  simp only [markers, Finset.mem_filter, Finset.mem_univ, true_and] at hl
  cases l with
  | nv a b =>
    obtain ⟨h1, h2⟩ := hl
    simp only [marked_nv] at h2
    simp only [on_nv] at h1
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨(q.1 - a).val, Finset.mem_range.mpr h2, ?_⟩
    have ha : q.1 - (((q.1 - a).val : ℕ) : F) = a := by simp
    rw [ha, h1]; congr 1; ring
  | v c =>
    simp only [on_v] at hl
    simp [hl.1]

lemma card_markers_le (q : Pt) : (markers q).card ≤ 14 := by
  calc (markers q).card ≤ _ := Finset.card_le_card (markers_subset q)
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 13 + 1 := by
        gcongr
        · exact Finset.card_image_le.trans (by simp)
        · simp

/-- Secant lines of `T`. -/
def secants (T : Finset Pt) : Finset Line := Finset.univ.filter (fun l => 2 ≤ (trace T l).card)

/-- Step 2: an admissible set has at most `14 |T|` secants. -/
lemma card_secants_le (T : Finset Pt) (hT : Admissible T) : (secants T).card ≤ 14 * T.card := by
  have hsub : secants T ⊆ T.biUnion markers := by
    intro l hl
    simp only [secants, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨q, hq, h1, h2⟩ := hT l hl
    exact Finset.mem_biUnion.mpr ⟨q, hq, by simp [markers, h1, h2]⟩
  calc (secants T).card ≤ (T.biUnion markers).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ T, (markers q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ T, 14 := Finset.sum_le_sum (fun q _ => card_markers_le q)
    _ = 14 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Step 3: `t(t-1)·#secants ≥ 160 t |T| - 12640 t - |T|(|T|-1)` for every `t ≥ 1`. -/
lemma secants_lower (T : Finset Pt) (t : ℤ) (ht : 1 ≤ t) :
    160 * t * T.card - 12640 * t - T.card * (T.card - 1 : ℤ) ≤ t * (t - 1) * (secants T).card := by
  -- per-line inequality, summed
  have key : ∀ l : Line, ((trace T l).card - 1 : ℤ) * (2 * t - (trace T l).card) ≤
      t * (t - 1) * (if 2 ≤ (trace T l).card then 1 else 0) := by
    intro l
    set j := (trace T l).card
    by_cases h : 2 ≤ j
    · simp only [h, if_true, mul_one]
      have : (0 : ℤ) ≤ ((j : ℤ) - t) * ((j : ℤ) - t - 1) := by
        rcases le_or_gt (j : ℤ) t with h' | h'
        · nlinarith
        · nlinarith
      nlinarith
    · simp only [h, if_false, mul_zero]
      interval_cases j <;> simp <;> omega
  have hsum := Finset.sum_le_sum (fun l (_ : l ∈ (Finset.univ : Finset Line)) => key l)
  have e1 : ∑ l : Line, (((trace T l).card : ℤ) - 1) * (2 * t - (trace T l).card) =
      -(∑ l : Line, (((trace T l).card : ℤ) * ((trace T l).card - 1))) +
        2 * t * (∑ l : Line, ((trace T l).card : ℤ)) - 2 * t * 6320 := by
    have h : ∀ l : Line, (((trace T l).card : ℤ) - 1) * (2 * t - (trace T l).card) =
        -(((trace T l).card : ℤ) * ((trace T l).card - 1)) + 2 * t * (trace T l).card - 2 * t :=
      fun l => by ring
    simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_line]
    simp only [nsmul_eq_mul]; push_cast; ring
  have e2 : (∑ l : Line, ((trace T l).card : ℤ)) = 80 * T.card := by
    exact_mod_cast sum_trace T
  have e3 : (∑ l : Line, (((trace T l).card : ℤ) * ((trace T l).card - 1))) =
      T.card * (T.card - 1 : ℤ) := by
    have := sum_trace_pairs T
    have hcast : ∀ n : ℕ, ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * (n - 1) := by
      intro n; cases n <;> simp [Nat.succ_sub_one]
    rw [← hcast, ← this]; push_cast [hcast]; rfl
  have e4 : (∑ l : Line, t * (t - 1) * (if 2 ≤ (trace T l).card then (1 : ℤ) else 0)) =
      t * (t - 1) * (secants T).card := by
    rw [← Finset.mul_sum, Finset.sum_boole]; rfl
  rw [e1, e2, e3] at hsum
  rw [e4] at hsum
  linarith

/-- No admissible set has size in `[161, 320]`. -/
lemma no_admissible_window (T : Finset Pt) (hT : Admissible T) (h1 : 161 ≤ T.card)
    (h2 : T.card ≤ 320) : False := by
  have hN := card_secants_le T hT
  set s := T.card with hs
  set N := (secants T).card
  have hN' : (N : ℤ) ≤ 14 * s := by exact_mod_cast hN
  have h1' : (161 : ℤ) ≤ s := by exact_mod_cast h1
  have h2' : (s : ℤ) ≤ 320 := by exact_mod_cast h2
  rcases le_or_gt s 236 with h | h
  · have := secants_lower T 3 (by norm_num)
    have h' : (s : ℤ) ≤ 236 := by exact_mod_cast h
    nlinarith
  rcases le_or_gt s 309 with h' | h'
  · have := secants_lower T 4 (by norm_num)
    have h3 : (237 : ℤ) ≤ s := by exact_mod_cast h
    have h4 : (s : ℤ) ≤ 309 := by exact_mod_cast h'
    nlinarith
  · have := secants_lower T 5 (by norm_num)
    have h3 : (310 : ℤ) ≤ s := by exact_mod_cast h'
    nlinarith

/-- **Main theorem.** The marked plane `(79, 𝔪)` admits no winning plane da-tree. -/
theorem no_winning_plane_tree (D : PTree) : ¬ D.Winning := by
  rintro ⟨hv, ha, hroot⟩
  obtain ⟨T, hT, h1, h2⟩ := PTree.window 161 (by norm_num) D hv ha
    (by rw [hroot, Finset.card_univ]; simp [ZMod.card])
  exact no_admissible_window T hT h1 (by omega)

end Lab.NCI
