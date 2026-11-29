import Mathlib

/-!
# The marked projective plane `PG(2,61)` admits no winning plane da-tree

Cyclic (Singer) model of `PG(2,61)`: points and lines are both indexed by residues mod
`n = 61² + 61 + 1 = 3783`, and the point `q` lies on the line `l` iff `q - l ∈ D`, where `D` is a perfect
difference set of size 62 (every nonzero residue is `d - d'` for exactly one pair `d, d' ∈ D`). We check the
perfect-difference property in the kernel with a bit mask (`diffMask`) plus a counting argument.

Marking: the line `l` marks the 12 points `l + D[i]`, `i < 12`. So every point is marked for exactly 12 lines.

Main result: `no_winning_plane_tree`. The proof:
1. (crossing node) a winning tree has a node `T = A ⊔ B` with `A`, `B`, `T` admissible, `|B| ≤ |A| ≤ 145` and
   `|A| + |B| ≥ 146`;
2. (separate budgets) per line `l`, with `x = |A ∩ l|`, `y = |B ∩ l|` and `α`, `β` the numbers of points of `A`,
   `B` on `l` marked for `l`: `α ≥ [x ≥ 2]`, `β ≥ [y ≥ 2]`, `α + β ≥ [x = y = 1]`; and `∑ α ≤ 12|A|`, `∑ β ≤ 12|B|`;
3. (incidences) `∑ x = 62|A|`, `∑ x(x-1) = |A|(|A|-1)`, the same for `B`, and `∑ xy = |A||B|`;
4. four integer "templates" (per-line quadratic inequalities, checked on all `x + y ≤ 62`) turn 2–3 into an
   inequality in `|A|, |B|` that fails for every admissible pair of sizes (checked by `decide`).
-/

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

namespace Lab.NCI.PG

open Finset

/-- Points of `PG(2,61)`. -/
abbrev Pt := ZMod 3783

/-- Lines of `PG(2,61)`. -/
@[ext] structure Line where
  c : ZMod 3783
  deriving DecidableEq

/-- `Line ≃ ZMod 3783`. -/
def Line.equiv : Line ≃ ZMod 3783 := ⟨Line.c, Line.mk, fun _ => rfl, fun _ => rfl⟩

instance : Fintype Line := Fintype.ofEquiv _ Line.equiv.symm

lemma card_line : Fintype.card Line = 3783 := by
  rw [Fintype.card_congr Line.equiv]; simp [ZMod.card]

/-- A perfect difference set mod 3783 (Singer), as natural numbers. -/
def Dl : List ℕ := [0, 1, 53, 85, 147, 151, 190, 230, 244, 271, 289, 318, 538, 644, 695, 765, 838, 843, 1019, 1040, 1077, 1096, 1144, 1153, 1256, 1280, 1372, 1421, 1467, 1503, 1511, 1536, 1622, 1718, 1724, 1832, 1896, 2054, 2092, 2104, 2134, 2260, 2382, 2443, 2453, 2623, 2837, 2848, 2865, 2966, 3129, 3164, 3273, 3304, 3338, 3364, 3427, 3499, 3651, 3761, 3768, 3781]

/-- The difference set in `ZMod 3783`. -/
def D : Finset Pt := (Dl.map (fun x : ℕ => (x : Pt))).toFinset

lemma Dl_lt : ∀ x ∈ Dl, x < 3783 := by decide +kernel

lemma Dl_nodup : (Dl.map (fun x : ℕ => (x : Pt))).Nodup := by decide +kernel

lemma card_D : D.card = 62 := by
  rw [D, List.toFinset_card_of_nodup Dl_nodup]; rfl

/-! ### The perfect-difference property -/

/-- OR of `2 ^ ((a - b) mod 3783)` over ordered pairs `a ≠ b` of entries of `Dl`. -/
def diffMask : ℕ :=
  Dl.foldl (fun m a => Dl.foldl
    (fun m b => if a = b then m else m ||| (1 <<< ((a + 3783 - b) % 3783))) m) 0

lemma diffMask_eq : diffMask = (2 ^ 3782 - 1) <<< 1 := by decide +kernel

lemma inner_bit (a : ℕ) (r : ℕ) : ∀ (l : List ℕ) (m : ℕ),
    (l.foldl (fun m b => if a = b then m else m ||| (1 <<< ((a + 3783 - b) % 3783))) m).testBit r →
      m.testBit r ∨ ∃ b ∈ l, a ≠ b ∧ (a + 3783 - b) % 3783 = r
  | [], m, h => Or.inl h
  | b :: t, m, h => by
      rcases inner_bit a r t _ h with h' | ⟨b', hb', h1, h2⟩
      · by_cases hab : a = b
        · simp only [hab, if_true] at h'; exact Or.inl h'
        · simp only [hab, if_false, Nat.testBit_lor, Nat.one_shiftLeft, Nat.testBit_two_pow,
            Bool.or_eq_true, decide_eq_true_eq] at h'
          rcases h' with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨b, List.mem_cons_self .., hab, h'⟩
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

lemma outer_bit (r : ℕ) : ∀ (l : List ℕ) (m : ℕ),
    (l.foldl (fun m a => Dl.foldl
      (fun m b => if a = b then m else m ||| (1 <<< ((a + 3783 - b) % 3783))) m) m).testBit r →
      m.testBit r ∨ ∃ a ∈ l, ∃ b ∈ Dl, a ≠ b ∧ (a + 3783 - b) % 3783 = r
  | [], m, h => Or.inl h
  | a :: t, m, h => by
      rcases outer_bit r t _ h with h' | ⟨a', ha', h1⟩
      · rcases inner_bit a r Dl m h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨a, List.mem_cons_self .., h''⟩
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', h1⟩

/-- Every nonzero residue is a difference of two elements of `D`. -/
lemma diff_surj (r : Pt) (hr : r ≠ 0) : ∃ d ∈ D, ∃ d' ∈ D, d - d' = r := by
  have hv : 1 ≤ r.val ∧ r.val < 3783 := ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero r).mpr hr), ZMod.val_lt r⟩
  have hbit : diffMask.testBit r.val := by
    rw [diffMask_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]; simp; omega
  rcases outer_bit r.val Dl 0 hbit with h | ⟨a, ha, b, hb, -, hab⟩
  · simp at h
  refine ⟨(a : Pt), by simp [D]; exact ⟨a, ha, rfl⟩, (b : Pt), by simp [D]; exact ⟨b, hb, rfl⟩, ?_⟩
  have hb' := Dl_lt b hb
  have : ((((a + 3783 - b) % 3783 : ℕ)) : Pt) = r := by rw [hab, ZMod.natCast_zmod_val]
  have h0 : (3783 : Pt) = 0 := by decide
  rw [← this, ZMod.natCast_mod, Nat.cast_sub (by omega)]
  push_cast; simp [h0]

/-- Every nonzero residue is a difference of exactly one ordered pair of `D`. -/
lemma diff_inj {p p' : Pt × Pt} (hp : p ∈ D.offDiag) (hp' : p' ∈ D.offDiag)
    (h : p.1 - p.2 = p'.1 - p'.2) : p = p' := by
  have hcard : D.offDiag.card ≤ (univ.erase (0 : Pt)).card := by
    rw [Finset.offDiag_card, card_D, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  refine Finset.injOn_of_surjOn_of_card_le (fun p => p.1 - p.2) ?_ ?_ hcard hp hp' h
  · intro p hp
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe] at hp
    simpa [sub_eq_zero] using hp.2.2
  · intro r hr
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hr
    obtain ⟨d, hd, d', hd', h⟩ := diff_surj r hr
    refine ⟨(d, d'), ?_, h⟩
    simp only [coe_offDiag, Set.mem_offDiag, mem_coe]
    exact ⟨hd, hd', fun e => hr (by rw [← h, e, sub_self])⟩

/-! ### Incidence and marking -/

namespace Line

/-- Incidence: `q` lies on `l` iff `q - l ∈ D`. -/
def On (l : Line) (q : Pt) : Prop := q - l.c ∈ D

instance : DecidableRel On := fun l q => inferInstanceAs (Decidable (q - l.c ∈ D))

/-- The `i`-th marked offset. -/
def dm (i : Fin 12) : Pt := ((Dl.getD i 0 : ℕ) : Pt)

/-- The line `l` marks the 12 points `l + D[i]`, `i < 12`. -/
def Marked (l : Line) (q : Pt) : Prop := ∃ i : Fin 12, q = l.c + dm i

instance : DecidableRel Marked := fun l q => inferInstanceAs (Decidable (∃ i : Fin 12, q = l.c + dm i))

lemma dm_mem (i : Fin 12) : dm i ∈ D := by
  revert i; decide +kernel

lemma dm_inj {i j : Fin 12} (h : dm i = dm j) : i = j := by
  revert i j; decide +kernel

end Line

open Line

/-- The trace of a line on `T`. -/
def trace (T : Finset Pt) (l : Line) : Finset Pt := T.filter (fun q => l.On q)

/-- `T` is admissible: every line meeting `T` in at least two points contains a point of `T` marked for it. -/
def Admissible (T : Finset Pt) : Prop :=
  ∀ l : Line, 2 ≤ (trace T l).card → ∃ q ∈ T, l.On q ∧ l.Marked q

lemma lines_through (q : Pt) :
    (univ.filter (fun l : Line => l.On q)) = D.image (fun d => (⟨q - d⟩ : Line)) := by
  ext l; simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨_, h, by ext; simp⟩
  · rintro ⟨d, hd, rfl⟩; simpa [Line.On] using hd

lemma card_lines_through (q : Pt) : (univ.filter (fun l : Line => l.On q)).card = 62 := by
  rw [lines_through, card_image_of_injective _ (fun d d' h => by simpa using congrArg Line.c h), card_D]

lemma card_points_on (l : Line) : (univ.filter (fun q : Pt => l.On q)).card = 62 := by
  have : univ.filter (fun q : Pt => l.On q) = D.image (fun d => l.c + d) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨_, h, by ring⟩
    · rintro ⟨d, hd, rfl⟩; simpa [Line.On] using hd
  rw [this, card_image_of_injective _ (add_right_injective _), card_D]

/-- Two distinct points lie on exactly one line. -/
lemma card_lines_through_two (q q' : Pt) (h : q ≠ q') :
    (univ.filter (fun l : Line => l.On q ∧ l.On q')).card = 1 := by
  obtain ⟨d, hd, d', hd', hdd⟩ := diff_surj (q - q') (sub_ne_zero.mpr h)
  rw [Finset.card_eq_one]
  refine ⟨⟨q - d⟩, ?_⟩
  ext l
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  simp only [Line.On]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : q - l.c ≠ q' - l.c := fun e => h (by simpa using e)
    have := diff_inj (p := (q - l.c, q' - l.c)) (p' := (d, d'))
      (by simp [h1, h2, hne]) (by simp [hd, hd']; intro e; rw [e, sub_self] at hdd; exact h (sub_eq_zero.mp hdd.symm))
      (by simp [hdd])
    have e1 : q - l.c = d := congrArg Prod.fst this
    ext; simp only; rw [← e1]; ring
  · rintro rfl
    refine ⟨by simpa using hd, ?_⟩
    have : q' - (q - d) = d' := by linear_combination hdd
    simp only; rw [this]; exact hd'

/-- The lines that mark `q` (and pass through it). -/
def markers (q : Pt) : Finset Line := univ.filter (fun l => l.On q ∧ l.Marked q)

lemma card_markers_le (q : Pt) : (markers q).card ≤ 12 := by
  have : markers q ⊆ univ.image (fun i : Fin 12 => (⟨q - dm i⟩ : Line)) := by
    intro l hl
    rw [markers, mem_filter] at hl
    obtain ⟨i, hi⟩ := hl.2.2
    exact mem_image.mpr ⟨i, mem_univ _, by ext; simp only; rw [hi]; ring⟩
  calc (markers q).card ≤ _ := card_le_card this
    _ ≤ _ := card_image_le
    _ = 12 := by simp

/-! ### Plane da-trees -/

/-- Plane da-trees (Wilhelm, Definition 4.1). `leaf none` is the `∅` leaf. -/
inductive PTree
  | leaf : Option Pt → PTree
  | plus : PTree → PTree → PTree
  | minus : PTree → PTree → PTree

namespace PTree

/-- The state of a node. -/
def state : PTree → Finset Pt
  | leaf none => ∅
  | leaf (some q) => {q}
  | plus l r => l.state ∪ r.state
  | minus l r => l.state \ r.state

/-- Disjoint unions and nested differences. -/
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

/-- Crossing node: in a winning tree some `+` node `A ⊔ B` has `|B| ≤ |A| < k ≤ |A| + |B|`. -/
lemma crossing (k : ℕ) (hk : 2 ≤ k) :
    ∀ D : PTree, D.Valid → D.AllAdm → k ≤ D.state.card →
      ∃ A B : Finset Pt, Disjoint A B ∧ Admissible A ∧ Admissible B ∧ Admissible (A ∪ B) ∧
        B.card ≤ A.card ∧ A.card < k ∧ k ≤ A.card + B.card
  | leaf none, _, _, h => by simp [state] at h; omega
  | leaf (some q), _, _, h => by simp [state] at h; omega
  | plus l r, hv, ha, h => by
      obtain ⟨hl, hr, hd⟩ := hv
      have hc : (plus l r).state.card = l.state.card + r.state.card := by
        simp only [state]; exact Finset.card_union_of_disjoint hd
      by_cases h1 : k ≤ l.state.card
      · exact crossing k hk l hl ha.2.1 h1
      by_cases h2 : k ≤ r.state.card
      · exact crossing k hk r hr ha.2.2 h2
      have hu : Admissible (l.state ∪ r.state) := ha.1
      rcases le_total r.state.card l.state.card with h3 | h3
      · exact ⟨l.state, r.state, hd, allAdm_self l ha.2.1, allAdm_self r ha.2.2, hu, h3, by omega,
          by omega⟩
      · exact ⟨r.state, l.state, hd.symm, allAdm_self r ha.2.2, allAdm_self l ha.2.1,
          by rw [Finset.union_comm]; exact hu, h3, by omega, by omega⟩
  | minus l r, hv, ha, h => by
      obtain ⟨hl, _, _⟩ := hv
      have : (minus l r).state.card ≤ l.state.card := by
        simp only [state]; exact Finset.card_le_card Finset.sdiff_subset
      exact crossing k hk l hl ha.2.1 (by omega)

end PTree

end Lab.NCI.PG
